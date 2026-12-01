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
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
  have := hinv.nc_max; have := hinv.node_pool_lt; omega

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

/-- The cells of the node of a root of a soft heap are not cells of the item pool. -/
private theorem SHInv.root_cell_ne_item {w ic₀ nc₀ maxItems maxNodes : ℕ} {h : SHHandle}
    {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) {t : SHTree} (ht : t ∈ roots)
    {iid j k : ℕ} (hiid : iid ≤ maxItems) (hj : j < 12) (hk : k < 3) :
    h.nodeBase + 12 * t.rootId + j ≠ h.itemBase + 3 * iid + k :=
  hinv.pools_disj_node_item ((hinv.nodeIds_range t.rootId
    (mem_forestNodeIds ht t.rootId_mem_nodeIds)).2.trans hinv.nc_max) hiid hj hk

private theorem extractPopItem_spec {rt w itemBase nodeBase id r ck : ℕ}
    {it₀ : SHItem} {rest : List SHItem} {l r' : Option SHTree} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hx_mem : TreeMemRep rt itemBase nodeBase s.mem (.node id r ck (it₀ :: rest) l r'))
    (hx_lt : nodeBase + 12 * id + 11 < s.frontier)
    (hit_lt : itemBase + 3 * it₀.id + 2 < s.frontier)
    (hdisj : ∀ it ∈ it₀ :: rest, ∀ j < 12, ∀ k < 3,
      nodeBase + 12 * id + j ≠ itemBase + 3 * it.id + k) :
    let d : Fin 3 → ℕ := ![itemBase, nodeBase, id]
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (extractPopItem d)) ∧
    memoryCost (extractPopItem d) s ≤ 8 ∧
    (Memory.spec 0).clientResult s (extractPopItem d) = (it₀.val, ck) ∧
    let s' := (Memory.spec 0).clientState s (extractPopItem d)
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a →
      a = nodeBase + 12 * id + 3 ∨ a = nodeBase + 12 * id + 4 ∨
      a = nodeBase + 12 * id + 5) ∧
    s'.mem (nodeBase + 12 * id) = ck ∧
    s'.mem (nodeBase + 12 * id + 1) = r ∧
    s'.mem (nodeBase + 12 * id + 2) = targetSize rt r ∧
    s'.mem (nodeBase + 12 * id + 3) = rest.length ∧
    ItemListRep itemBase s'.mem (s'.mem (nodeBase + 12 * id + 4))
      (s'.mem (nodeBase + 12 * id + 5)) rest ∧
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
    refine .read_bind (by omega) (.read_bind (by omega) (.read_bind (by omega) ?_))
    rw [hck, hhead, hsz]
    refine .read_bind (by omega) (.read_bind (by omega) ?_)
    rw [hit0]
    framed_triple
    all_goals refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;> split_ifs <;>
      omega
  obtain ⟨hv, hm, hfr, hframe, hres, h3, h4, h5⟩ := FramedTriple.realization_of_frontier_eq hft
  have hagree (a : ℕ) (h3 : a ≠ nodeBase + 12 * id + 3) (h4 : a ≠ nodeBase + 12 * id + 4)
      (h5 : a ≠ nodeBase + 12 * id + 5) :
      ((Memory.spec 0).clientState s (extractPopItem ![itemBase, nodeBase, id])).mem a =
        s.mem a :=
    by_contra fun hne => by
      rcases hframe a hne with h | h | h <;> [exact h3 h; exact h4 h; exact h5 h]
  refine ⟨hv, hm, hres, hfr, hframe, (hagree _ (by omega) (by omega) (by omega)).trans hck,
    (hagree _ (by omega) (by omega) (by omega)).trans hrk,
    (hagree _ (by omega) (by omega) (by omega)).trans htgt, h3, ?_, fun hr => ?_⟩
  · rw [h4, h5]
    refine ItemListRep.congr (fun it hit k hk => (hagree _ ?_ ?_ ?_).symm) hrest_il <;>
      exact (hdisj it (List.mem_cons_of_mem _ hit) _ (by decide) k hk).symm
  · rw [h4]
    exact (hr ▸ hrest_il).1

private theorem unlinkLinks_spec {w nodeBase : ℕ} {s : Memory.State}
    {pre suf : List SHTree} {x : SHTree} (hwf : Memory.WellFormed w s)
    (hrep : RootListRep nodeBase s.mem 0 (pre ++ [x] ++ suf))
    (hinfo : ∀ t ∈ pre ++ [x] ++ suf, 0 < t.rootId ∧ nodeBase + 12 * t.rootId + 11 < s.frontier)
    (hnd : ((pre ++ [x] ++ suf).map SHTree.rootId).Nodup) :
    let d : Fin 3 → ℕ := ![nodeBase, (pre ++ [x] ++ suf).head?.elim 0 SHTree.rootId, x.rootId]
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (unlinkLinks d)) ∧
    memoryCost (unlinkLinks d) s ≤ 4 ∧
    (Memory.spec 0).clientResult s (unlinkLinks d) =
      ((pre ++ suf).head?.elim 0 SHTree.rootId, pre.getLast?.elim 0 SHTree.rootId) ∧
    let s' := (Memory.spec 0).clientState s (unlinkLinks d)
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a →
      (∃ r0, suf.head? = some r0 ∧ a = nodeBase + 12 * r0.rootId + 9) ∨
      (∃ u, pre.getLast? = some u ∧ a = nodeBase + 12 * u.rootId + 10)) ∧
    RootListLinksOnly nodeBase s'.mem 0 suf pre ∧
    RootListRep nodeBase s'.mem (pre.getLast?.elim 0 SHTree.rootId) suf := by
  have hrep' := hrep
  rw [List.append_assoc] at hrep'
  obtain ⟨hpre_links, hx_rk, hx9, hx10, -, hsuf_rep⟩ := RootListRep.split_append hrep'
  have hx_lt := (hinfo x (by simp)).2
  -- `P` and `N` are the previous and next roots of `x` (`0` when absent).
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
    cases suf with
    | nil => simp [hN]
    | cons r0 _ => exact fun _ => (hinfo r0 (by simp)).2
  have hPfit : Fits w P := hx9 ▸ hwf.mem_fits _
  replace hx10 : s.mem (nodeBase + 12 * x.rootId + 10) = N := by simpa using hx10
  have hNfit : Fits w N := hx10 ▸ hwf.mem_fits _
  -- The program sets the previous link of `N` to `P` and the next link of `P` to `N`.
  have hft : Memory.FramedTriple w s
      (unlinkLinks ![nodeBase, (pre ++ [x] ++ suf).head?.elim 0 SHTree.rootId, x.rootId]) 4
      {a | (N ≠ 0 ∧ a = nodeBase + 12 * N + 9) ∨ (P ≠ 0 ∧ a = nodeBase + 12 * P + 10)}
      fun r t => t.frontier = s.frontier ∧ r = ((pre ++ suf).head?.elim 0 SHTree.rootId, P) ∧
        (N ≠ 0 → t.mem (nodeBase + 12 * N + 9) = P) ∧
        (P ≠ 0 → t.mem (nodeBase + 12 * P + 10) = N) := by
    unfold unlinkLinks
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine .read_bind (by omega) (.read_bind (by omega) ?_)
    rw [hx9, hx10]
    framed_triple
    all_goals first
      | exact .inl ⟨‹_›, rfl⟩
      | exact .inr ⟨‹_›, rfl⟩
      | refine ⟨rfl, Prod.ext ?_ (by omega), fun _ => ?_, fun _ => ?_⟩
    all_goals first
      | exact (hP_lt ‹_›).2
      | exact hP0 (by omega)
      | ((try simp only [Function.update_apply]); (try split_ifs) <;> omega)
  obtain ⟨hv, hm, hfr, hframe, hres, hB, hC⟩ := FramedTriple.realization_of_frontier_eq hft
  -- Every other cell of a root's record is unchanged.
  have hkeep : ∀ (t : SHTree) j, j < 12 → (j = 9 → N ≠ 0 → t.rootId ≠ N) →
      (j = 10 → P ≠ 0 → t.rootId ≠ P) →
      ((Memory.spec 0).clientState s (unlinkLinks
        ![nodeBase, (pre ++ [x] ++ suf).head?.elim 0 SHTree.rootId, x.rootId])).mem
        (nodeBase + 12 * t.rootId + j) = s.mem (nodeBase + 12 * t.rootId + j) := by
    intro t j hj h9 h10
    by_contra hne
    rcases hframe _ hne with ⟨hN0, heq⟩ | ⟨hP0, heq⟩
    · exact h9 (by omega) hN0 (by omega)
    · exact h10 (by omega) hP0 (by omega)
  have hN_some : N ≠ 0 → ∃ r0, suf.head? = some r0 ∧ N = r0.rootId := by
    cases suf <;> simp [hN]
  have hP_some : P ≠ 0 → ∃ u, pre.getLast? = some u ∧ P = u.rootId := by
    cases h : pre.getLast? <;> simp [hP, h]
  -- Distinct root ids: no root before `x` has the id `N`, and no root after it has the id `P`.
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
  refine ⟨hv, hm, hres, hfr, fun a ha => ?_, ?_, ?_⟩
  · rcases hframe a ha with ⟨hN0, rfl⟩ | ⟨hP0, rfl⟩
    · obtain ⟨r0, hr0, hNr⟩ := hN_some hN0; exact .inl ⟨r0, hr0, by rw [hNr]⟩
    · obtain ⟨u, hu, hPu⟩ := hP_some hP0; exact .inr ⟨u, hu, by rw [hPu]⟩
  · rcases List.eq_nil_or_concat' pre with rfl | ⟨pre', u, rfl⟩
    · trivial
    · obtain ⟨hpre', hu_rk, hu9, -⟩ := rootListLinksOnly_snoc.mp hpre_links
      have hPu : P = u.rootId := by simp [hP]
      have hu0 := (hinfo u (by simp)).1
      have hsepu : ∀ t ∈ pre', t.rootId ≠ u.rootId := fun t ht =>
        (List.nodup_append.mp (by simpa using hnd_pre :
          (pre'.map SHTree.rootId ++ [u.rootId]).Nodup)).2.2 _ (List.mem_map_of_mem ht) _
          (List.mem_singleton_self _)
      refine rootListLinksOnly_snoc.mpr ⟨rootListLinksOnly_congr (fun t ht j hj =>
        (hkeep t j (by omega) (fun _ => hsepN t (by simp [ht])) fun _ _ => hPu ▸ hsepu t ht).symm)
        hpre'.skip_second, fun v hv => (hu_rk x (by simp)).trans (hx_rk v hv),
        (hkeep u 9 (by omega) (fun _ => hsepN u (by simp)) (by omega)).trans hu9,
        hPu ▸ hC (by omega)⟩
  · cases suf with
    | nil => trivial
    | cons r0 suf' =>
      obtain ⟨hr0_rk, -, hr0_10, hr0_11, htail⟩ := hsuf_rep
      have hr0 := (hinfo r0 (by simp)).1
      have hsepr0 : ∀ t ∈ suf', t.rootId ≠ r0.rootId := fun t ht h =>
        (List.nodup_cons.mp (List.nodup_cons.mp hnd_suf).2).1 (h ▸ List.mem_map_of_mem ht)
      refine ⟨hr0_rk, hB hr0.ne',
        (hkeep r0 10 (by omega) (by omega) fun _ => hsepP r0 (by simp)).trans hr0_10,
        (hkeep r0 11 (by omega) (by omega) (by omega)).trans hr0_11,
        RootListRep.congr (fun t ht j hj => (hkeep t j (by omega) (fun _ _ => hsepr0 t ht)
          fun _ => hsepP t (by simp [ht])).symm) htail⟩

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
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (extractUnlinkLeaf d)) ∧
    extractUnlinkLeafSafe w d s ∧
    memoryCost (extractUnlinkLeaf d) s ≤ 4 + 6 * pre.length ∧
    (Memory.spec 0).clientResult s (extractUnlinkLeaf d) =
      (pre ++ suf).head?.elim 0 SHTree.rootId ∧
    let s' := (Memory.spec 0).clientState s (extractUnlinkLeaf d)
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a →
      (∃ t ∈ pre ++ suf, ∃ j, (j = 9 ∨ j = 10 ∨ j = 11) ∧ a = nodeBase + 12 * t.rootId + j)) ∧
    RootListRep nodeBase s'.mem 0 (pre ++ suf) := by
  obtain ⟨hv_u, hm_u, hres_u, hfr_u, hmem_u, hlinks_u, hsuf_u⟩ :=
    unlinkLinks_spec hwf hrep (fun t ht => (hinfo t ht).2) hnd
  generalize hs₁ : (Memory.spec 0).clientState s
    (unlinkLinks ![nodeBase, (pre ++ [x] ++ suf).head?.elim 0 SHTree.rootId, x.rootId]) = s₁
    at hfr_u hmem_u hlinks_u hsuf_u
  -- The links `+9..+11` of the roots of `pre ++ suf`, which the two steps may change.
  let S : Set ℕ :=
    {a | ∃ t ∈ pre ++ suf, ∃ j, (j = 9 ∨ j = 10 ∨ j = 11) ∧ a = nodeBase + 12 * t.rootId + j}
  have hmem_u' : ∀ a, s₁.mem a ≠ s.mem a → a ∈ S := by
    intro a ha
    rcases hmem_u a ha with ⟨r0, hr0, rfl⟩ | ⟨u, hu, rfl⟩
    · exact ⟨r0, List.mem_append_right _ (List.mem_of_head? hr0), 9, Or.inl rfl, rfl⟩
    · exact ⟨u, List.mem_append_left _ (List.mem_of_getLast? hu), 10, Or.inr (Or.inl rfl), rfl⟩
  have hinfo₁ : ∀ t ∈ pre ++ suf, s₁.mem (nodeBase + 12 * t.rootId) = t.ckey ∧ 0 < t.rootId ∧
      nodeBase + 12 * t.rootId + 11 < s₁.frontier := by
    intro t ht
    have h0 := hinfo t (mem_append_mid_of_mem ht)
    have hck : s₁.mem (nodeBase + 12 * t.rootId) = s.mem (nodeBase + 12 * t.rootId) :=
      by_contra fun hdiff => by obtain ⟨_, _, j, hj, heq⟩ := hmem_u' _ hdiff; omega
    exact ⟨hck.trans h0.1, h0.2.1, hfr_u ▸ h0.2.2⟩
  have hnd₁ : ((pre ++ suf).map SHTree.rootId).Nodup :=
    (((List.sublist_cons_self x suf).append_left pre).map _).nodup (by simpa using hnd)
  obtain ⟨hv_s, hsafe_s, hm_s, hfr_s, hmem_s, hrep_s⟩ := updateSuffixMinUp_spec h16
    (hs₁ ▸ wellFormed_clientState hwf hv_u) hlinks_u hsuf_u hinfo₁ hnd₁ hfuel
  generalize hs₂ : (Memory.spec 0).clientState s₁
    (updateSuffixMinUp ![nodeBase, pre.getLast?.elim 0 SHTree.rootId, fuel]) = s₂
    at hfr_s hmem_s hrep_s
  have hfr : s₂.frontier = s.frontier := hfr_s.trans hfr_u
  have hft : Memory.FramedTriple w s (extractUnlinkLeaf
      ![nodeBase, (pre ++ [x] ++ suf).head?.elim 0 SHTree.rootId, x.rootId, fuel])
      (4 + 6 * pre.length) S fun r t =>
        t.frontier = s.frontier ∧ r = (pre ++ suf).head?.elim 0 SHTree.rootId ∧ t = s₂ := by
    have := (FramedTriple.of_realization hv_u (by rw [hs₁]; exact hfr_u)
      (S := S) (by rw [hs₁]; exact hmem_u')).mono (Q' := fun r t => r = _ ∧ t = s₁) hm_u
      fun r t h => ⟨h.1.trans hres_u, h.2.trans hs₁⟩
    have := (FramedTriple.of_realization hv_s (by rw [hs₂]; exact hfr_s) (S := S) (by
      rw [hs₂]; intro a ha
      obtain ⟨t, ht, rfl⟩ := hmem_s a ha
      exact ⟨t, List.mem_append_left _ ht, 11, Or.inr (Or.inr rfl), rfl⟩)).mono
      (Q' := fun r t => r = _ ∧ t = s₂) hm_s fun r t h => ⟨h.1, h.2.trans hs₂⟩
    unfold extractUnlinkLeaf
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    framed_triple
  obtain ⟨hv, hm, hfr', hframe, hres, hs⟩ := FramedTriple.realization_of_frontier_eq hft
  refine ⟨hv, ?_, hm, hres, hfr', hframe, hs ▸ hrep_s⟩
  dsimp only [extractUnlinkLeafSafe]
  simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hres_u, hs₁]
  exact ⟨h16, hsafe_s⟩

private theorem popItem_node_mem_eq {nodeBase xId idx j : ℕ} {mem₁ mem : ℕ → ℕ}
    (hframe : ∀ a, mem₁ a ≠ mem a →
      a = nodeBase + 12 * xId + 3 ∨ a = nodeBase + 12 * xId + 4 ∨
      a = nodeBase + 12 * xId + 5)
    (hj : j < 12) (hne : idx ≠ xId ∨ (j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 5)) :
    mem₁ (nodeBase + 12 * idx + j) = mem (nodeBase + 12 * idx + j) := by
  by_contra hdiff
  rcases hframe _ hdiff with heq | heq | heq <;> omega

private theorem popItem_item_mem_eq {w ic₀ nc₀ maxItems maxNodes xId iid k : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State} {mem₁ : ℕ → ℕ}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s)
    (hx_le : xId ≤ h.nodeCount) (hi_le : iid ≤ maxItems) (hk : k < 3)
    (hframe : ∀ a, mem₁ a ≠ s.mem a →
      a = h.nodeBase + 12 * xId + 3 ∨ a = h.nodeBase + 12 * xId + 4 ∨
      a = h.nodeBase + 12 * xId + 5) :
    mem₁ (h.itemBase + 3 * iid + k) = s.mem (h.itemBase + 3 * iid + k) := by
  by_contra hdiff
  have := hinv.ic_max; have := hinv.nc_max
  rcases hframe _ hdiff with heq | heq | heq <;>
    exact hinv.pools_disj_node_item (by omega) (by omega) (by decide) hk heq.symm

private theorem popItem_treeMemRep {w ic₀ nc₀ maxItems maxNodes xId : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State} {mem₁ : ℕ → ℕ}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s)
    (hx_le : xId ≤ h.nodeCount)
    (hframe : ∀ a, mem₁ a ≠ s.mem a →
      a = h.nodeBase + 12 * xId + 3 ∨ a = h.nodeBase + 12 * xId + 4 ∨
      a = h.nodeBase + 12 * xId + 5)
    {t : SHTree} (ht_mem : TreeMemRep h.rankThreshold h.itemBase h.nodeBase s.mem t)
    (hnd : ∀ id ∈ t.nodeIds, id ≠ xId)
    (hit : ∀ it ∈ t.allItems, it.id ≤ maxItems) :
    TreeMemRep h.rankThreshold h.itemBase h.nodeBase mem₁ t :=
  TreeMemRep.congr
    (fun id hid _ hj => (popItem_node_mem_eq hframe (by omega) (Or.inl (hnd id hid))).symm)
    (fun it hitm _ hk =>
      (popItem_item_mem_eq hinv hx_le (hit it hitm) hk hframe).symm)
    ht_mem

/-- After the head item of the middle root `x` is popped (changing only cells `+3..+5` of `x`),
the forest with `x` replaced by the popped tree keeps `ForestPoolIds`. -/
private theorem popItem_forestPoolIds {w ic₀ nc₀ maxItems maxNodes xId xRank xCk : ℕ}
    {it₀ : SHItem} {restIt : List SHItem} {xLeft xRight : Option SHTree}
    {h : SHHandle} {pre suf : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    {mem₁ : ℕ → ℕ}
    (hinv₀ : SHInv w ic₀ nc₀ maxItems maxNodes h
      (pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf) created s)
    (hframe : ∀ a, mem₁ a ≠ s.mem a →
      a = h.nodeBase + 12 * xId + 3 ∨ a = h.nodeBase + 12 * xId + 4 ∨
      a = h.nodeBase + 12 * xId + 5) :
    ForestPoolIds nc₀ h.nodeCount ic₀ h.itemCount h.nodeBase
      (pre ++ [.node xId xRank xCk restIt xLeft xRight] ++ suf) mem₁ := by
  have hnd_ids : forestNodeIds (pre ++ [.node xId xRank xCk restIt xLeft xRight] ++ suf) =
      forestNodeIds (pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf) := by
    simp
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
  · rw [hnd_ids] at hnot
    have hne_x : idx ≠ xId := fun he => hnot (by simp [he])
    rw [popItem_node_mem_eq hframe (by decide) (Or.inl hne_x),
      hinv₀.dead_nodes_empty idx h1 h2 hnot]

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
        [x].countP (fun t => decide (t.rank = k)) := by
      simp only [List.countP_singleton, hx'_rk]
    have hcnt : (pre ++ [x'] ++ suf).countP (fun t => decide (t.rank = k)) =
        (pre ++ [x] ++ suf).countP (fun t => decide (t.rank = k)) := by
      simp only [List.countP_append, hmid]
    omega
  · intro k
    have hl := hinv₀.live_rank_le k
    have hck := hcrk k
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero] at hl ⊢
    omega
  · exact forall_mem_replace_mid (fun t ht => hinv₀.rank_le t (mem_append_mid_of_mem ht))
      (hx'_rk ▸ hinv₀.rank_le x hx_in)

private theorem upd_node_mem_eq {nodeBase id j : ℕ} {pre : List SHTree} {x' : SHTree}
    {mem₂ mem_def : ℕ → ℕ}
    (hmem_u : ∀ a, mem₂ a ≠ mem_def a → ∃ u ∈ pre ++ [x'], a = nodeBase + 12 * u.rootId + 11)
    (hj_lt : j < 12) (hj : j ≠ 11) :
    mem₂ (nodeBase + 12 * id + j) = mem_def (nodeBase + 12 * id + j) := by
  by_contra hdiff
  rcases hmem_u _ hdiff with ⟨u, _, heq⟩
  omega

private theorem upd_item_mem_eq {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {pre suf : List SHTree} {x x' : SHTree} {created : ℕ → ℕ} {s : Memory.State}
    {mem₂ mem_def : ℕ → ℕ} {iid k : ℕ}
    (hinv₀ : SHInv w ic₀ nc₀ maxItems maxNodes h (pre ++ [x] ++ suf) created s)
    (hx'_rt : x'.rootId = x.rootId)
    (hmem_u : ∀ a, mem₂ a ≠ mem_def a → ∃ u ∈ pre ++ [x'], a = h.nodeBase + 12 * u.rootId + 11)
    (hi_le : iid ≤ maxItems) (hk : k < 3) :
    mem₂ (h.itemBase + 3 * iid + k) = mem_def (h.itemBase + 3 * iid + k) := by
  by_contra hdiff
  rcases hmem_u _ hdiff with ⟨u, hu, heq⟩
  have hu_old : u.rootId ∈ forestNodeIds (pre ++ [x] ++ suf) := by
    rcases List.mem_append.mp hu with hp | hx'm
    · exact mem_forestNodeIds (List.mem_append_left _ (List.mem_append_left _ hp))
        u.rootId_mem_nodeIds
    · rw [List.mem_singleton.mp hx'm, hx'_rt]
      exact mem_forestNodeIds (by simp) x.rootId_mem_nodeIds
  have hu_le := (hinv₀.nodeIds_range u.rootId hu_old).2
  have := hinv₀.nc_max; have := hinv₀.ic_max
  exact hinv₀.pools_disj_node_item (nid := u.rootId) (iid := iid) (j := 11)
    (by omega) (by omega) (by decide) hk heq.symm

private theorem extractFixup_leaf_nil_spec {w ic₀ nc₀ maxItems maxNodes fuel xId xRank xCk : ℕ}
    {it₀ : SHItem} {h : SHHandle} {pre suf : List SHTree} {created : ℕ → ℕ}
    {s s₁ : Memory.State}
    (hinv₀ : SHInv w ic₀ nc₀ maxItems maxNodes h
      (pre ++ [.node xId xRank xCk [it₀] none none] ++ suf) created s)
    (hfr₁ : s₁.frontier = s.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hmem₁_frame : ∀ a, s₁.mem a ≠ s.mem a →
      a = h.nodeBase + 12 * xId + 3 ∨ a = h.nodeBase + 12 * xId + 4 ∨
      a = h.nodeBase + 12 * xId + 5)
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
    let x : SHTree := .node xId xRank xCk [it₀] none none
    let xPop : SHTree := .node xId xRank xCk [] none none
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
        totalPhi h.rankThreshold (pre ++ [x] ++ suf) + 70 := by
  let x : SHTree := .node xId xRank xCk [it₀] none none
  let xPop : SHTree := .node xId xRank xCk [] none none
  have h16 := hinv₀.fits16
  have hx_in : x ∈ pre ++ [x] ++ suf := by simp [x]
  have hx_val := hinv₀.trees_valid x hx_in
  have hx_lt : h.nodeBase + 12 * xId + 11 < s₁.frontier := (hinfo₁ x hx_in).2.2
  have hxl_eq : s₁.mem (h.nodeBase + 12 * xId + 6) = 0 := hxPop_mem.left_eq
  have hxr_eq : s₁.mem (h.nodeBase + 12 * xId + 7) = 0 := hxPop_mem.right_eq
  have hsz_eq : s₁.mem (h.nodeBase + 12 * xId + 3) = 0 := hxPop_mem.size_eq
  have hpre_fuel : pre.length ≤ fuel := by
    have hp_le : pre.length ≤ xRank := by
      simpa [SHTree.rank] using rootList_pre_length_le_rank hrl₁.pairwise_rank
    have hxr : xRank ≤ h.nodeCount - nc₀ := hinv₀.rank_le x hx_in
    have hle_fuel : 100 * (maxItems + 1) ≤ shFuelBound h.rankThreshold maxItems :=
      Nat.mul_le_mul_right _ (by omega)
    have := hinv₀.nc_roots_le; have := hinv₀.ic_max; have := hinv₀.ic_le; omega
  have hun := extractUnlinkLeaf_spec h16 hwf₁ hrl₁ hinfo₁ hnd_roots hpre_fuel
  rcases hun with ⟨hv_u, hsafe_u, hm_u, hres_u, hfr_u, hmem_u, hrep_u⟩
  have hrt_x : x.rootId = xId := rfl
  rw [hrt_x, ← hinv₀.firstRoot_eq] at hv_u hsafe_u hm_u hres_u hfr_u hmem_u hrep_u
  generalize hs₂ : (Memory.spec 0).clientState s₁
    (extractUnlinkLeaf ![h.nodeBase, h.firstRoot, xId, fuel]) = s₂ at hfr_u hmem_u hrep_u
  have hwf₂ : Memory.WellFormed w s₂ := hs₂ ▸ wellFormed_clientState hwf₁ hv_u
  have hsafe : extractFixupSafe w
      ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel] s₁ := by
    dsimp only [extractFixupSafe]; simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one,
                                     Matrix.cons_val]
    rw [hxl_eq, hxr_eq, hsz_eq]
    exact ⟨h16, fun h => by simp at h, fun _ _ => hsafe_u, fun h => by simp at h⟩
  obtain ⟨hv, hm, -, hres, hs_eq⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s₁ (extractFixup ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel])
        (4 + 6 * pre.length + 4) Set.univ
        fun r t => r = (pre ++ suf).head?.elim 0 SHTree.rootId ∧ t = s₂ by
    have := FramedTriple.univ_of_realization hv_u hm_u hres_u hs₂
    unfold extractFixup
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine .read_bind (by omega) (.read_bind (by omega) (.read_bind (by omega) (.read_bind
      (by omega) ?_)))
    simp only [hxl_eq, hxr_eq, hsz_eq, and_self, ↓reduceIte]
    framed_triple)
  have htrees₂ : ∀ t ∈ pre ++ suf,
      TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₂.mem t := by
    intro t ht
    refine TreeMemRep.congr (fun id hid j hj => ?_) (fun it hit k hk => ?_)
      (hother_mem₁ t ht)
    · symm; by_contra hdiff
      rcases hmem_u _ hdiff with ⟨u, hu, j', _, heq⟩; omega
    · symm; by_contra hdiff
      obtain ⟨u, hu, j', hj', heq⟩ := hmem_u _ hdiff
      exact hinv₀.root_cell_ne_item (mem_append_mid_of_mem hu)
        (hinv₀.item_le (mem_append_mid_of_mem ht) hit) (by omega) hk heq.symm
  have hsubN : (forestNodeIds (pre ++ suf)).Sublist (forestNodeIds (pre ++ [x] ++ suf)) := by
    simp only [forestNodeIds_append]
    exact (List.sublist_append_left _ _).append (List.Sublist.refl _)
  have hsubI : (forestItemIds (pre ++ suf)).Sublist (forestItemIds (pre ++ [x] ++ suf)) := by
    simp only [forestItemIds_append]
    exact (List.sublist_append_left _ _).append (List.Sublist.refl _)
  have hinv₂ : SHInv w ic₀ nc₀ maxItems maxNodes
      ⟨h.itemBase, h.nodeBase, (pre ++ suf).head?.elim 0 SHTree.rootId,
        h.itemCount, h.nodeCount, h.rankThreshold⟩ (pre ++ suf) created s₂ := by
    refine ⟨h16, hwf₂, hinv₀.ic_le, hinv₀.ic_max, hinv₀.nc_le, hinv₀.nc_max,
      hinv₀.pool_cap, ?_, hfr_u ▸ hfr₁ ▸ hinv₀.item_pool_lt,
      hfr_u ▸ hfr₁ ▸ hinv₀.node_pool_lt, hinv₀.pools_disj, hinv₀.fits_fuel,
      hsubN.nodup hinv₀.nodeIds_nodup, fun id hid => hinv₀.nodeIds_range id (hsubN.mem hid),
      hsubI.nodup hinv₀.itemIds_nodup, fun id hid => hinv₀.itemIds_range id (hsubI.mem hid), ?_,
      fun t ht => hinv₀.trees_valid t (mem_append_mid_of_mem ht), htrees₂, hrep_u, rfl,
      hinv₀.created_zero, ?_, ?_, fun t ht => hinv₀.rank_le t (mem_append_mid_of_mem ht)⟩
    · have := hinv₀.nc_roots_le; simp only [List.length_append] at this ⊢; omega
    · intro idx h1 h2 hnot
      have h21 : s₂.mem (h.nodeBase + 12 * idx + 4) =
          s₁.mem (h.nodeBase + 12 * idx + 4) := by
        by_contra hdiff
        rcases hmem_u _ hdiff with ⟨u, _, j, hj, heq⟩
        rcases hj with rfl | rfl | rfl <;> omega
      by_cases hx_eq : idx = xId
      · subst hx_eq; rw [h21, hxPop_head_nil]
      · have h_not_old : idx ∉ forestNodeIds (pre ++ [x] ++ suf) := by simpa [x, hx_eq] using hnot
        rw [h21, popItem_node_mem_eq hmem₁_frame (by decide) (Or.inl hx_eq),
          hinv₀.dead_nodes_empty idx h1 h2 h_not_old]
    · intro k
      have hc := hinv₀.created_step k
      simp only [List.countP_append, List.countP_cons, List.countP_nil] at hc ⊢
      omega
    · intro k
      have hl := hinv₀.live_rank_le k
      simp only [List.map_append, List.sum_append] at hl ⊢
      omega
  refine ⟨hv, hsafe, ?_, ?_, pre ++ suf, ?_, ?_, ?_, ?_⟩
  · rw [hs_eq]; exact hfr_u
  · intro a ha; rw [hs_eq] at ha
    rcases hmem_u a ha with ⟨u, hu, j, hj, rfl⟩
    exact hinv₀.root_cell_inPool (mem_append_mid_of_mem hu) (by omega)
  · rw [hres, hs_eq]; exact hinv₂
  · simp [SHTree.allItems_node]
  · intro p hp; exact ⟨p.2, by simpa [xPop] using hp, le_rfl⟩
  · have hm_q : (memoryCost (extractFixup
        ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel]) s₁ : ℚ) ≤
        8 + 6 * (pre.length : ℚ) := by
      exact_mod_cast (show _ ≤ 8 + 6 * pre.length by omega)
    have hpw := hrl₁.pairwise_rank
    have hpre_le : (pre.length : ℚ) ≤ (xRank : ℚ) := by
      exact_mod_cast (rootList_pre_length_le_rank hpw)
    have hx_phi : 30 ≤ x.phi h.rankThreshold := by
      have h1 : 0 ≤ x.itemPhiSum h.rankThreshold := x.itemPhiSum_nonneg h.rankThreshold
      have hnc : x.nodeCount = 1 := by simp [x, SHTree.nodeCount_node]
      have hphi : x.phi h.rankThreshold =
          120 * x.itemPhiSum h.rankThreshold + 30 * (x.nodeCount : ℚ) := rfl
      rw [hphi, hnc]
      norm_num
      linarith
    have hpop_nn : 0 ≤ popDeficit h.rankThreshold x := popDeficit_nonneg h.rankThreshold x
    have hrc_s : rootCredit x.rank = 86 + 6 * (xRank : ℚ) := rfl
    simp only [totalPhi_append]
    rw [totalPhi_cons, totalPhi_nil, add_zero, hrc_s]
    linarith

private theorem extractFixup_defill_spec {w ic₀ nc₀ maxItems maxNodes fuel xId xRank xCk : ℕ}
    {it₀ : SHItem} {restIt : List SHItem} {xLeft xRight : Option SHTree}
    {h : SHHandle} {pre suf : List SHTree} {created : ℕ → ℕ} {s s₁ : Memory.State}
    (hinv₀ : SHInv w ic₀ nc₀ maxItems maxNodes h
      (pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf) created s)
    (hfr₁ : s₁.frontier = s.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hmem₁_frame : ∀ a, s₁.mem a ≠ s.mem a →
      a = h.nodeBase + 12 * xId + 3 ∨ a = h.nodeBase + 12 * xId + 4 ∨
      a = h.nodeBase + 12 * xId + 5)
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
    let x : SHTree := .node xId xRank xCk (it₀ :: restIt) xLeft xRight
    let xPop : SHTree := .node xId xRank xCk restIt xLeft xRight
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
        totalPhi h.rankThreshold (pre ++ [x] ++ suf) + 70 := by
  let x : SHTree := .node xId xRank xCk (it₀ :: restIt) xLeft xRight
  let xPop : SHTree := .node xId xRank xCk restIt xLeft xRight
  have h16 := hinv₀.fits16
  have hx_in : x ∈ pre ++ [x] ++ suf := by simp [x]
  have hx_val := hinv₀.trees_valid x hx_in
  have hx_lt : h.nodeBase + 12 * xId + 11 < s₁.frontier := (hinfo₁ x hx_in).2.2
  have hxl_eq : s₁.mem (h.nodeBase + 12 * xId + 6) = xLeft.elim 0 SHTree.rootId :=
    hxPop_mem.left_eq
  have hxr_eq : s₁.mem (h.nodeBase + 12 * xId + 7) = xRight.elim 0 SHTree.rootId :=
    hxPop_mem.right_eq
  have hsz_eq : s₁.mem (h.nodeBase + 12 * xId + 3) = restIt.length := hxPop_mem.size_eq
  have htgt_eq : s₁.mem (h.nodeBase + 12 * xId + 2) = targetSize h.rankThreshold xRank :=
    hxPop_mem.target_eq
  have hnc_le : h.nodeCount ≤ nc₀ + 2 * (maxItems - ic₀) := by
    have := hinv₀.nc_roots_le; have := hinv₀.nc_le; have := hinv₀.ic_max; omega
  have hxp_val : ZipCurValid h.rankThreshold 0 xPop := by
    dsimp only [x] at hx_val
    rcases hx_val with ⟨_, hcap, hlb, hok, hk8, _, hlr, hlv, hrr, hrv⟩
    exact ⟨by dsimp only [xPop, SHTree.items, SHTree.rank]; rw [List.length_cons] at hcap; omega,
      hlb, fun it hit => hok it (List.mem_cons_of_mem _ hit),
      fun hr it hit => hk8 hr it (List.mem_cons_of_mem _ hit),
      fun _ => hnonleaf, fun c hc => ⟨hlr c hc, hlv c hc⟩, fun c hc => ⟨hrr c hc, hrv c hc⟩⟩
  obtain ⟨hv_def, hsafe_def, hfr_def, hframe_def, hlink_def, hother_def, x', hx'_rt, hx'_rk,
    hx'_val, hx'_pop, hx'_crk, hx'_mem, hids_def, hperm_def, hent_def, hx'_phi⟩ :=
    defill_forest_spec h16 hwf₁ hinv₀.pool_cap (hfr₁ ▸ hinv₀.item_pool_lt)
      (hfr₁ ▸ hinv₀.node_pool_lt) hinv₀.pools_disj hnc_le hinv₀.ic_max
      (popItem_forestPoolIds hinv₀ hmem₁_frame) hxp_val hxPop_mem hother_mem₁ hfuel_ge hf_fit
  replace hx'_rk : x'.rank = xRank := hx'_rk
  have hxpop_rt : xPop.rootId = xId := rfl
  rw [hxpop_rt] at hv_def hsafe_def hfr_def hframe_def hlink_def hother_def hx'_rt
  rw [hxpop_rt] at hx'_mem hids_def hx'_phi
  generalize hs_def : (Memory.spec 0).clientState s₁ (defill ![h.itemBase, h.nodeBase, xId, fuel]) =
    s_def at hfr_def hframe_def hlink_def hother_def hx'_mem hids_def
  have hwf_def : Memory.WellFormed w s_def := hs_def ▸ wellFormed_clientState hwf₁ hv_def
  have hlink : ∀ t ∈ pre ++ [x] ++ suf, ∀ j, j = 9 ∨ j = 10 ∨ j = 11 →
      s₁.mem (h.nodeBase + 12 * t.rootId + j) = s_def.mem (h.nodeBase + 12 * t.rootId + j) :=
    fun t ht j hj => by
      have := (hinv₀.nodeIds_range t.rootId (mem_forestNodeIds ht t.rootId_mem_nodeIds)).2
      have := hinv₀.nc_max
      exact (hlink_def _ (by omega) j (by omega) (by omega)).symm
  have hp_le : pre.length ≤ xRank := by
    simpa [SHTree.rank] using rootList_pre_length_le_rank hrl₁.pairwise_rank
  rw [List.append_assoc] at hrl₁
  obtain ⟨hpl, hx_lt_suf, hx9, hx10, -, hsuf₁⟩ := RootListRep.split_append hrl₁
  rw [List.singleton_append] at hpl
  have hpre_links_def : RootListLinksOnly h.nodeBase s_def.mem 0 suf (pre ++ [x']) := by
    rw [rootListLinksOnly_snoc]
    refine ⟨rootListLinksOnly_congr (fun t ht j hj => hlink t (by simp [ht]) j (by omega))
      (RootListLinksOnly.replace_head (x := x) hx'_rt hx'_rk hpl), fun u hu => ?_, ?_, ?_⟩
    · rw [hx'_rk]; exact hx_lt_suf u hu
    · rw [hx'_rt]; exact (hlink x hx_in 9 (Or.inl rfl)).symm.trans hx9
    · rw [hx'_rt]; exact (hlink x hx_in 10 (Or.inr (Or.inl rfl))).symm.trans hx10
  have hlast_eq : (pre ++ [x']).getLast?.elim 0 SHTree.rootId = xId := by
    simp [List.getLast?_append, hx'_rt]
  have hsuf_rep_def : RootListRep h.nodeBase s_def.mem
      ((pre ++ [x']).getLast?.elim 0 SHTree.rootId) suf := by
    rw [hlast_eq]
    exact RootListRep.congr (fun t ht => hlink t (by simp [ht])) hsuf₁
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
    have hmap_eq : ((pre ++ [x']) ++ suf).map SHTree.rootId =
        ((pre ++ [x]) ++ suf).map SHTree.rootId := by
      simp only [List.append_assoc, List.map_append, List.map_cons, hx'_rt]; rfl
    rw [hmap_eq]; exact hnd_roots
  have hfuel_upd : (pre ++ [x']).length ≤ fuel := by
    have hxr : xRank ≤ h.nodeCount - nc₀ := hinv₀.rank_le x hx_in
    have hle_fuel : 100 * (maxItems + 1) ≤ shFuelBound h.rankThreshold maxItems :=
      Nat.mul_le_mul_right _ (by omega)
    have := hinv₀.ic_max; have := hinv₀.ic_le
    simp only [List.length_append, List.length_singleton]; omega
  obtain ⟨hv_u, hsafe_u, hm_u, hfr_u, hmem_u, hrep_u⟩ :=
    updateSuffixMinUp_spec h16 hwf_def hpre_links_def hsuf_rep_def hinfo_def hnd_def hfuel_upd
  rw [hlast_eq] at hv_u hsafe_u hm_u hfr_u hmem_u hrep_u
  generalize hs₂ : (Memory.spec 0).clientState s_def (updateSuffixMinUp ![h.nodeBase, xId, fuel]) =
    s₂ at hfr_u hmem_u hrep_u
  have hwf₂ : Memory.WellFormed w s₂ := hs₂ ▸ wellFormed_clientState hwf_def hv_u
  have hsafe : extractFixupSafe w
      ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel] s₁ := by
    dsimp only [extractFixupSafe]; simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one,
                                     Matrix.cons_val]
    rw [hxl_eq, hxr_eq, hsz_eq, htgt_eq, hs_def]
    exact ⟨h16, fun _ => hrest_sz_fit, fun h => absurd h hnl_rw, fun _ _ => ⟨hsafe_def, hsafe_u⟩⟩
  obtain ⟨hv, hm, -, hres, hs_eq⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s₁ (extractFixup ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel])
        (memoryCost (defill ![h.itemBase, h.nodeBase, xId, fuel]) s₁ +
          memoryCost (updateSuffixMinUp ![h.nodeBase, xId, fuel]) s_def + 4) Set.univ
        fun r t => r = h.firstRoot ∧ t = s₂ by
    have := FramedTriple.univ_of_realization hv_def le_rfl rfl hs_def
    have := FramedTriple.univ_of_realization hv_u le_rfl rfl hs₂
    unfold extractFixup
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine .read_bind (by omega) (.read_bind (by omega) (.read_bind (by omega) (.read_bind
      (by omega) ?_)))
    simp only [hxl_eq, hxr_eq, hsz_eq, htgt_eq, hnl_rw, hlt_tgt, ↓reduceIte]
    framed_triple)
  have hall₂ : ∀ t ∈ pre ++ [x'] ++ suf,
      TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₂.mem t := fun t ht =>
    TreeMemRep.congr (fun _ _ _ hj => (upd_node_mem_eq hmem_u (by omega) (by omega)).symm)
      (fun it hit _ hk => (upd_item_mem_eq hinv₀ hx'_rt hmem_u
        (by have := (hids_def.itemIds_range it.id (mem_forestItemIds ht hit)).2
            have := hinv₀.ic_max; omega) hk).symm)
      (hall_def t ht)
  have hfirst₂ : h.firstRoot = ((pre ++ [x']) ++ suf).head?.elim 0 SHTree.rootId := by
    rw [hinv₀.firstRoot_eq]
    cases pre with
    | nil => exact hx'_rt.symm
    | cons _ _ => rfl
  have hinv₂ : SHInv w ic₀ nc₀ maxItems maxNodes h ((pre ++ [x']) ++ suf) created s₂ :=
    shInv_replace_mid hinv₀ hwf₂ (hfr_u.trans (hfr_def.trans hfr₁))
      (hids_def.congr fun _ _ _ => upd_node_mem_eq hmem_u (by omega) (by omega)) hx'_val
      (fun t ht => hall₂ t (mem_append_mid_of_mem ht)) (hall₂ x' (by simp))
      hrep_u hfirst₂ hx'_rk (fun k => by simpa [xPop, SHTree.countRank_node] using hx'_crk k)
  have hnd_h : (⟨h.itemBase, h.nodeBase, h.firstRoot, h.itemCount, h.nodeCount,
      h.rankThreshold⟩ : SHHandle) = h := by cases h; rfl
  refine ⟨hv, hsafe, ?_, ?_, (pre ++ [x']) ++ suf, ?_, hperm_def, hent_def, ?_⟩
  · rw [hs_eq]; exact hfr_u.trans hfr_def
  · intro a ha; rw [hs_eq] at ha
    by_cases h2d : s₂.mem a = s_def.mem a
    · exact hframe_def a (by rwa [h2d] at ha)
    · rcases hmem_u a h2d with ⟨u, hu, rfl⟩
      have := hids_def.nodeIds_range u.rootId
        (mem_forestNodeIds (List.mem_append_left _ hu) u.rootId_mem_nodeIds)
      have := hinv₀.nc_max
      right; omega
  · rw [hres, hs_eq, hnd_h]; exact hinv₂
  · have hm_u_q : (memoryCost (updateSuffixMinUp ![h.nodeBase, xId, fuel]) s_def : ℚ) ≤
        6 * ((pre.length : ℚ) + 1) := by
      have h1 : (memoryCost (updateSuffixMinUp ![h.nodeBase, xId, fuel]) s_def : ℚ) ≤
          6 * ((pre ++ [x']).length : ℚ) := by exact_mod_cast hm_u
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h1
      exact h1
    have hp_le_q : (pre.length : ℚ) ≤ (xRank : ℚ) := by exact_mod_cast hp_le
    have hxp_phi : xPop.phi h.rankThreshold + 120 * (h.rankThreshold : ℚ) ≤
        x.phi h.rankThreshold := by
      simp only [SHTree.phi, SHTree.itemPhiSum_node, SHTree.nodeCount_node,
        xPop, x, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hge := itemPhi_ge_threshold h.rankThreshold xRank
      linarith
    have hcost_upd : 6 * (xRank : ℚ) + 6 ≤
        popDeficit h.rankThreshold x + 6 * (h.rankThreshold : ℚ) + 6 := by
      by_cases hr_le : xRank ≤ h.rankThreshold
      · have hr_q : (xRank : ℚ) ≤ (h.rankThreshold : ℚ) := by exact_mod_cast hr_le
        have hpd := popDeficit_nonneg h.rankThreshold x
        linarith
      · have hr_gt : h.rankThreshold < xRank := by omega
        rcases targetSize_even_of_gt hr_gt with ⟨m, hm2⟩
        have hle2 : 2 * (restIt.length + 1) ≤ targetSize h.rankThreshold xRank := by omega
        have hsub : targetSize h.rankThreshold xRank ≤
            2 * (targetSize h.rankThreshold xRank -
              min (restIt.length + 1) (targetSize h.rankThreshold xRank)) := by omega
        have hsub_q : (targetSize h.rankThreshold xRank : ℚ) ≤
            2 * ((targetSize h.rankThreshold xRank -
              min (restIt.length + 1) (targetSize h.rankThreshold xRank) : ℕ) : ℚ) := by
          exact_mod_cast hsub
        have hpop_lb : 6 * (targetSize h.rankThreshold xRank : ℚ) ≤
            popDeficit h.rankThreshold x := by
          dsimp only [popDeficit, x, SHTree.left, SHTree.right, SHTree.rank, SHTree.items]
          simp only [hnonleaf, ↓reduceIte, List.length_cons]
          linarith
        have hr_ts : (xRank : ℚ) ≤
            (targetSize h.rankThreshold xRank : ℚ) + (h.rankThreshold : ℚ) := by
          exact_mod_cast rank_le_targetSize_add h.rankThreshold xRank
        linarith
    have hpd_nil : popDeficit h.rankThreshold x' = 0 := hx'_pop
    have hrc_eq : rootCredit xRank = rootCredit x.rank := rfl
    have hrt_nn : (0 : ℚ) ≤ (h.rankThreshold : ℚ) := Nat.cast_nonneg _
    have hmq := (Nat.cast_le (α := ℚ)).mpr hm
    push_cast at hmq
    simp only [totalPhi_append, totalPhi_cons, totalPhi_nil, add_zero, hx'_rk]
    rw [hpd_nil, hrc_eq]
    linarith

/-- `extractFixup` on a root that needs no fixing (a leaf with items left, or a non-leaf whose
item list is still long enough) only reads the root's record and returns `firstRoot`. -/
private theorem extractFixup_pure_spec {w itemBase nodeBase firstRoot xId fuel : ℕ}
    {s : Memory.State} (hlt : nodeBase + 12 * xId + 11 < s.frontier)
    (hleaf : s.mem (nodeBase + 12 * xId + 6) = 0 ∧ s.mem (nodeBase + 12 * xId + 7) = 0 →
      s.mem (nodeBase + 12 * xId + 3) ≠ 0)
    (hbig : ¬(s.mem (nodeBase + 12 * xId + 6) = 0 ∧ s.mem (nodeBase + 12 * xId + 7) = 0) →
      ¬s.mem (nodeBase + 12 * xId + 3) + s.mem (nodeBase + 12 * xId + 3) <
        s.mem (nodeBase + 12 * xId + 2)) :
    let d : Fin 5 → ℕ := ![itemBase, nodeBase, firstRoot, xId, fuel]
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (extractFixup d)) ∧
    memoryCost (extractFixup d) s ≤ 4 ∧
    (Memory.spec 0).clientResult s (extractFixup d) = firstRoot ∧
    (Memory.spec 0).clientState s (extractFixup d) = s := by
  obtain ⟨hv, hm, -, hres, hs⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s (extractFixup ![itemBase, nodeBase, firstRoot, xId, fuel]) 4
        Set.univ fun r t => r = firstRoot ∧ t = s by
    unfold extractFixup
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine .read_bind (by omega) (.read_bind (by omega) (.read_bind (by omega) (.read_bind
      (by omega) ?_)))
    by_cases hl : s.mem (nodeBase + 12 * xId + 6) = 0 ∧ s.mem (nodeBase + 12 * xId + 7) = 0
    · simp only [hl, hleaf hl, and_self, ↓reduceIte]
      framed_triple
    · simp only [hl, hbig hl, ↓reduceIte]
      framed_triple)
  exact ⟨hv, hm, hres, hs⟩

private theorem extractFixup_spec {w ic₀ nc₀ maxItems maxNodes fuel xId xRank xCk : ℕ}
    {it₀ : SHItem} {restIt : List SHItem} {xLeft xRight : Option SHTree}
    {h : SHHandle} {pre suf : List SHTree} {created : ℕ → ℕ} {s s₁ : Memory.State}
    (hinv₀ : SHInv w ic₀ nc₀ maxItems maxNodes h
      (pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf) created s)
    (hfr₁ : s₁.frontier = s.frontier)
    (hwf₁ : Memory.WellFormed w s₁)
    (hmem₁_frame : ∀ a, s₁.mem a ≠ s.mem a →
      a = h.nodeBase + 12 * xId + 3 ∨ a = h.nodeBase + 12 * xId + 4 ∨
      a = h.nodeBase + 12 * xId + 5)
    (hxPop_mem : TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₁.mem
      (.node xId xRank xCk restIt xLeft xRight))
    (hxPop_head_nil : restIt = [] → s₁.mem (h.nodeBase + 12 * xId + 4) = 0)
    (hfuel_ge : shFuelBound h.rankThreshold maxItems ≤ fuel) (hf_fit : Fits w fuel) :
    let x : SHTree := .node xId xRank xCk (it₀ :: restIt) xLeft xRight
    let xPop : SHTree := .node xId xRank xCk restIt xLeft xRight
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
        totalPhi h.rankThreshold (pre ++ [x] ++ suf) + 70 := by
  let x : SHTree := .node xId xRank xCk (it₀ :: restIt) xLeft xRight
  let xPop : SHTree := .node xId xRank xCk restIt xLeft xRight
  have h16 := hinv₀.fits16
  have hx_in : x ∈ pre ++ [x] ++ suf := by simp [x]
  have hx_val := hinv₀.trees_valid x hx_in
  have hx_id_le : xId ≤ h.nodeCount :=
    (hinv₀.nodeIds_range xId (mem_forestNodeIds hx_in (by simp [x]))).2
  have hxl_eq : s₁.mem (h.nodeBase + 12 * xId + 6) = xLeft.elim 0 SHTree.rootId :=
    hxPop_mem.left_eq
  have hxr_eq : s₁.mem (h.nodeBase + 12 * xId + 7) = xRight.elim 0 SHTree.rootId :=
    hxPop_mem.right_eq
  have hsz_eq : s₁.mem (h.nodeBase + 12 * xId + 3) = restIt.length := hxPop_mem.size_eq
  have htgt_eq : s₁.mem (h.nodeBase + 12 * xId + 2) = targetSize h.rankThreshold xRank :=
    hxPop_mem.target_eq
  have hxl_zero_iff : xLeft.elim 0 SHTree.rootId = 0 ↔ xLeft = none := by
    cases xLeft with
    | none => simp
    | some c => simp [(hxPop_mem.left_mem c rfl).rootId_ne]
  have hxr_zero_iff : xRight.elim 0 SHTree.rootId = 0 ↔ xRight = none := by
    cases xRight with
    | none => simp
    | some c => simp [(hxPop_mem.right_mem c rfl).rootId_ne]
  have hother_mem₁ : ∀ t ∈ pre ++ suf,
      TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₁.mem t := fun t ht =>
    popItem_treeMemRep hinv₀ hx_id_le hmem₁_frame (hinv₀.trees_mem t (mem_append_mid_of_mem ht))
      (fun id hid heq => flatMap_mid_disjoint hinv₀.nodeIds_nodup ht hid
        (by rw [heq]; exact x.rootId_mem_nodeIds))
      (fun it hitm => hinv₀.item_le (mem_append_mid_of_mem ht) hitm)
  have hrl₁ : RootListRep h.nodeBase s₁.mem 0 (pre ++ [x] ++ suf) :=
    RootListRep.congr (fun _ _ _ hj =>
      (popItem_node_mem_eq hmem₁_frame (by rcases hj with rfl | rfl | rfl <;> decide)
        (Or.inr (by rcases hj with rfl | rfl | rfl <;> omega))).symm)
      hinv₀.rootList
  have hnd_roots : ((pre ++ [x] ++ suf).map SHTree.rootId).Nodup :=
    (map_rootId_sublist_forestNodeIds _).nodup hinv₀.nodeIds_nodup
  have hinfo₁ : ∀ t ∈ pre ++ [x] ++ suf, s₁.mem (h.nodeBase + 12 * t.rootId) = t.ckey ∧
      0 < t.rootId ∧ h.nodeBase + 12 * t.rootId + 11 < s₁.frontier := fun t ht =>
    ⟨forall_mem_replace_mid (P := fun t => s₁.mem (h.nodeBase + 12 * t.rootId) = t.ckey)
      (fun t ht => (hother_mem₁ t ht).ckey_eq) (x' := x) hxPop_mem.ckey_eq t ht,
      hfr₁ ▸ hinv₀.root_slot ht⟩
  have hx_lt : h.nodeBase + 12 * xId + 11 < s₁.frontier := (hinfo₁ x hx_in).2.2
  have hrest_sz_fit : Fits w (restIt.length + restIt.length) := by
    have hids₁ := popItem_forestPoolIds hinv₀ hmem₁_frame
    have hle := length_le_of_nodup_Ioc ((itemIds_sub_mid pre xPop suf).nodup hids₁.itemIds_nodup)
      fun id hid => hids₁.itemIds_range id ((itemIds_sub_mid pre xPop suf).mem hid)
    simp only [xPop, SHTree.itemIds_node, List.length_append, List.length_map] at hle
    have := hinv₀.ic_max
    have hsb : 2 * (maxItems + 1) ≤ shFuelBound h.rankThreshold maxItems :=
      Nat.mul_le_mul_right _ (by omega)
    exact hinv₀.fits_fuel.of_le (by omega)
  -- `extractFixup` unlinks an emptied leaf root and refills a short non-leaf root.
  by_cases hleaf_nil : xLeft = none ∧ xRight = none ∧ restIt = []
  · obtain ⟨rfl, rfl, rfl⟩ := hleaf_nil
    exact extractFixup_leaf_nil_spec hinv₀ hfr₁ hwf₁ hmem₁_frame hother_mem₁ hrl₁ hnd_roots
      hinfo₁ hxPop_mem (hxPop_head_nil rfl) hfuel_ge
  have hleaf_iff : (xLeft.elim 0 SHTree.rootId = 0 ∧ xRight.elim 0 SHTree.rootId = 0) ↔
      ¬(xLeft.isSome ∨ xRight.isSome) := by
    rw [hxl_zero_iff, hxr_zero_iff]; cases xLeft <;> cases xRight <;> simp
  by_cases hdefill : (xLeft.isSome ∨ xRight.isSome) ∧
      restIt.length + restIt.length < targetSize h.rankThreshold xRank
  · exact extractFixup_defill_spec hinv₀ hfr₁ hwf₁ hmem₁_frame hother_mem₁ hrl₁ hnd_roots
      hinfo₁ hrest_sz_fit hxPop_mem hdefill.1 (fun hl => hleaf_iff.mp hl hdefill.1) hdefill.2
      hfuel_ge hf_fit
  -- Otherwise the root keeps items and, if it has children, enough of them: nothing to fix.
  have hge : xLeft.isSome ∨ xRight.isSome →
      targetSize h.rankThreshold xRank ≤ restIt.length + restIt.length :=
    fun hnl => Nat.le_of_not_lt fun hlt => hdefill ⟨hnl, hlt⟩
  have hnil : restIt ≠ [] := by
    rintro rfl
    have := targetSize_pos h.rankThreshold xRank
    rcases xLeft with _ | c <;> rcases xRight with _ | c'
    exacts [hleaf_nil ⟨rfl, rfl, rfl⟩, by simp at hge; omega, by simp at hge; omega,
      by simp at hge; omega]
  obtain ⟨hv, hm, hres, hs_eq⟩ := extractFixup_pure_spec (w := w) (itemBase := h.itemBase)
    (firstRoot := h.firstRoot) (fuel := fuel) hx_lt (fun _ => by simpa [hsz_eq] using hnil)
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
    dsimp only [x] at hx_val
    rcases hx_val with ⟨_, hcap, hlb, hok, hk8, _, hlr, hlv, hrr, hrv⟩
    exact .node hnil (by rw [List.length_cons] at hcap; omega) hlb
      (fun it hit => hok it (List.mem_cons_of_mem _ hit))
      (fun hr it hit => hk8 hr it (List.mem_cons_of_mem _ hit))
      (fun hnl => by have := hge hnl; omega) hlr hlv hrr hrv
  have hinv₂ := shInv_replace_mid hinv₀ hwf₁ hfr₁ (popItem_forestPoolIds hinv₀ hmem₁_frame)
    hxPop_val hother_mem₁ hxPop_mem
    (RootListRep.replace_mid (x := x) (x' := xPop) rfl rfl rfl hrl₁)
    (by rw [hinv₀.firstRoot_eq]; cases pre <;> rfl) rfl (fun k => by simp)
  refine ⟨hv, hsafe, by rw [hs_eq], fun a ha => by rw [hs_eq] at ha; exact absurd rfl ha,
    pre ++ [xPop] ++ suf, by rw [hres, hs_eq]; exact hinv₂, .refl _,
    fun p hp => ⟨p.2, hp, le_rfl⟩, ?_⟩
  -- Amortized cost: popping an item frees potential, and a non-leaf's deficit grows by `12`.
  have hmq := (Nat.cast_le (α := ℚ)).mpr hm
  push_cast at hmq
  have hx_phi : xPop.phi h.rankThreshold ≤ x.phi h.rankThreshold := by
    simp only [SHTree.phi, SHTree.itemPhiSum_node, SHTree.nodeCount_node,
      xPop, x, List.length_cons, Nat.cast_add, Nat.cast_one]
    have := itemPhi_nonneg h.rankThreshold xRank
    linarith
  have hsub : targetSize h.rankThreshold xRank -
      min restIt.length (targetSize h.rankThreshold xRank) ≤
      (targetSize h.rankThreshold xRank -
        min (restIt.length + 1) (targetSize h.rankThreshold xRank)) + 1 := by omega
  have hsub_q : ((targetSize h.rankThreshold xRank -
      min restIt.length (targetSize h.rankThreshold xRank) : ℕ) : ℚ) ≤
      ((targetSize h.rankThreshold xRank -
        min (restIt.length + 1) (targetSize h.rankThreshold xRank) : ℕ) : ℚ) + 1 := by
    exact_mod_cast hsub
  have hpop_step : popDeficit h.rankThreshold xPop ≤ popDeficit h.rankThreshold x + 12 := by
    dsimp only [popDeficit, xPop, x, SHTree.left, SHTree.right, SHTree.rank, SHTree.items]
    by_cases hnl : xLeft.isSome ∨ xRight.isSome <;> simp only [hnl, ↓reduceIte, List.length_cons]
    · linarith
    · norm_num
  have hrc_eq : rootCredit xPop.rank = rootCredit x.rank := rfl
  simp only [totalPhi_append, totalPhi_cons, totalPhi_nil, add_zero]
  rw [hrc_eq]
  linarith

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
      simp +decide only [Matrix.cons_val, hfr0, ↓reduceIte, pure_bind]
      framed_triple
      cases h; simp_all)
    refine ⟨hv, ⟨h16, fun h0 => absurd hfr0 h0⟩, ?_⟩
    dsimp only
    rw [hres, hs]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a ha => absurd rfl ha,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_zero.mp hm⟩, fun h0 => absurd rfl h0⟩
  have hsm_spec := suffixMinTree_spec roots
  rcases hsm : suffixMinTree roots with _ | x
  · rw [hsm] at hsm_spec; exact absurd hsm_spec hne
  rw [hsm] at hsm_spec
  obtain ⟨hx_in, hx_min⟩ := hsm_spec
  obtain ⟨hfirst_pos, hfirst_lt⟩ :
      0 < h.firstRoot ∧ h.nodeBase + 12 * h.firstRoot + 11 < s.frontier := by
    obtain ⟨r0, rs, hr0⟩ := List.exists_cons_of_ne_nil hne
    rw [hinv.firstRoot_eq, hr0]
    exact hinv.root_slot (hr0 ▸ List.mem_cons_self)
  have hsm_mem : s.mem (h.nodeBase + 12 * h.firstRoot + 11) = x.rootId := by
    rw [hinv.firstRoot_eq, hinv.rootList.suffixMin_eq hne, hsm]; rfl
  have hmin_entries : ∀ p ∈ forestEntries roots, x.ckey ≤ p.2 := by
    intro p hp
    obtain ⟨t, ht, hp_t⟩ := List.mem_flatMap.mp hp
    exact (hx_min t ht).trans ((hinv.trees_valid t ht).ckey_le_allEntries p hp_t)
  obtain ⟨pre, suf, rfl⟩ : ∃ pre suf, roots = pre ++ [x] ++ suf := by
    obtain ⟨pre, suf, h⟩ := List.append_of_mem hx_in; exact ⟨pre, suf, by simpa using h⟩
  rcases x with ⟨xId, xRank, xCk, _ | ⟨it₀, restIt⟩, xLeft, xRight⟩
  · exact absurd rfl (hinv.trees_valid _ hx_in).items_ne
  let xPop : SHTree := .node xId xRank xCk restIt xLeft xRight
  -- Popping the head item `it₀` of the minimum root changes only the cells `+3..+5` of its node.
  have hx_slot := hinv.root_slot hx_in
  have hx_le : xId ≤ h.nodeCount :=
    (hinv.nodeIds_range xId (mem_forestNodeIds hx_in (by simp [SHTree.nodeIds_node]))).2
  have hitems : ∀ it ∈ (SHTree.node xId xRank xCk (it₀ :: restIt) xLeft xRight).allItems,
      it.id ≤ maxItems := fun it hit => hinv.item_le hx_in hit
  have hxNode_mem := hinv.trees_mem _ hx_in
  have hsz : s.mem (h.nodeBase + 12 * xId + 3) = restIt.length + 1 := hxNode_mem.size_eq
  have hit0 := hitems it₀ (by simp [SHTree.allItems_node])
  have := hinv.item_pool_lt
  obtain ⟨hv_pop, hm_pop, hres_pop, hfr_pop, hmem_pop, h0_pop, h1_pop, h2_pop, h3_pop, hil_pop,
      hnil_pop⟩ := extractPopItem_spec hwf hxNode_mem hx_slot.2 (by omega) fun it hit j hj k hk =>
      hinv.root_cell_ne_item hx_in (hitems it (by
        simp only [SHTree.allItems_node, List.mem_append]; exact .inl (.inl hit))) hj hk
  generalize hs₁ : (Memory.spec 0).clientState s (extractPopItem ![h.itemBase, h.nodeBase, xId]) =
    s₁ at hfr_pop hmem_pop h0_pop h1_pop h2_pop h3_pop hil_pop hnil_pop
  have hwf₁ : Memory.WellFormed w s₁ := hs₁ ▸ wellFormed_clientState hwf hv_pop
  have hchild : ∀ c, xLeft = some c ∨ xRight = some c →
      TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₁.mem c := by
    intro c hc
    have hx_nd := SHTree.nodeIds_head_not_mem ((nodeIds_sub_mid pre _ suf).nodup hinv.nodeIds_nodup)
    refine popItem_treeMemRep hinv hx_le hmem_pop
      (hc.elim (hxNode_mem.left_mem c) (hxNode_mem.right_mem c)) (fun id hid heq => ?_)
      fun it hit => hitems it ?_
    · subst heq; rcases hc with rfl | rfl <;> simp [hid] at hx_nd
    · rcases hc with rfl | rfl <;> simp [SHTree.allItems_node, hit]
  have hxPop_mem : TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₁.mem xPop :=
    .node hx_slot.1.ne' h0_pop h1_pop h2_pop h3_pop hil_pop
      ((popItem_node_mem_eq hmem_pop (by decide) (Or.inr (by decide))).trans hxNode_mem.left_eq)
      ((popItem_node_mem_eq hmem_pop (by decide) (Or.inr (by decide))).trans hxNode_mem.right_eq)
      (fun c hc => hchild c (.inl hc)) fun c hc => hchild c (.inr hc)
  -- Restoring the popped root.
  obtain ⟨hv_fix, hsafe_fix, hfr_fix, hmem_fix, roots', hinv', hperm', hemono', hphi_fix⟩ :=
    extractFixup_spec hinv hfr_pop hwf₁ hmem_pop hxPop_mem hnil_pop hfuel_ge hf_fit
  generalize hs₂ : (Memory.spec 0).clientState s₁
    (extractFixup ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel]) = s₂ at hfr_fix hmem_fix hinv'
  have hsm_rt : xId = s.mem (h.nodeBase + 12 * h.firstRoot + 11) := hsm_mem.symm
  have hsafe : shExtractMinSafe w (h, fuel) s := by
    dsimp only [shExtractMinSafe, shExtractMinRawSafe]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨h16, fun _ => ?_⟩
    rw [← hsm_rt, hs₁, hsz]
    exact ⟨by omega, hsafe_fix⟩
  obtain ⟨hv, hm, -, hres, hs⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s (shExtractMin (h, fuel))
        (8 + memoryCost (extractFixup ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel]) s₁ + 1)
        Set.univ fun r t =>
          r = ⟨⟨h.itemBase, h.nodeBase, (Memory.spec 0).clientResult s₁
            (extractFixup ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel]),
            h.itemCount, h.nodeCount, h.rankThreshold⟩, 1, it₀.val, xCk⟩ ∧ t = s₂ by
    have := FramedTriple.univ_of_realization hv_pop hm_pop hres_pop hs₁
    have := FramedTriple.univ_of_realization hv_fix le_rfl rfl hs₂
    unfold shExtractMin shExtractMinRaw
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hfirst_pos.ne', ↓reduceIte, bind_assoc]
    refine .read_bind (by omega) ?_
    rw [← hsm_rt]
    framed_triple)
  have hit₀_mem : (it₀, xCk) ∈
      forestEntries (pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf) := by simp
  refine ⟨hv, hsafe, ?_⟩
  dsimp only
  rw [hres, hs]
  refine ⟨rfl, rfl, rfl, rfl, rfl, hfr_fix.trans hfr_pop, fun a ha => ?_, fun h0 => absurd h0 hne,
    fun _ => ⟨rfl, it₀, roots', hit₀_mem, rfl, hinv.origKey_le_ckey _ hit₀_mem, hmin_entries,
      hinv', ?_, fun pe hpe => ?_, ?_⟩⟩
  · by_cases h21 : s₂.mem a = s₁.mem a
    · rw [h21] at ha
      rcases hmem_pop _ ha with rfl | rfl | rfl <;> exact hinv.root_cell_inPool hx_in (by decide)
    · exact hmem_fix a h21
  · refine (List.Perm.cons it₀ hperm').trans ?_
    simp only [forestItems_append, forestItems_cons, forestItems_nil, SHTree.allItems_node,
      List.append_assoc, List.cons_append]
    exact List.perm_middle.symm
  · obtain ⟨c₀, hc₀, hle⟩ := hemono' pe hpe
    refine ⟨c₀, flatMap_replace_mid_mem (fun a ha => ?_) hc₀, hle⟩
    simp only [SHTree.allEntries_node, List.map_cons] at ha ⊢
    exact (((List.sublist_cons_self _ _).append_right _).append_right _).subset ha
  · have hmq := (Nat.cast_le (α := ℚ)).mpr hm
    push_cast at hmq
    linarith

end Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap
