/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.WaitEntries
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1Common
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace.Base
import CslibFrontier.Foundations.Data.Fin.Prefix

/-!
# Pass-1 Overflow Cardinalities and Leaf Scan for Subtree Rebuilding

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5). Provides the pure bottom-up overflow cardinality facts for
`LeafSort.canonUnplacedDown`, shared Pass-1 coordinate, framing, and item-read helpers, and the
leaf-level Pass-1 scan loop (without `TreeMemRep` or any `V ≤ 2 ^ w` bound on its
`Memory.FramedTriple` specification):

1. **Pure overflow cardinalities and shared helpers (`§1`)**: `SubtreeLoadReady`, `pass1EdgeCost`,
   `pass1CoordTuple`, `pass1LeafPlaced`, `Pass1LeafDone`, `canonUnplacedDown` congruence and
   unfolding, per-fiber placement and overflow counts (`canonUnplacedDown_fiber_card`), and shared
   framing and item-read helpers (`pass1_waitRow_in_region`, `pass1_readItem_step`).
2. **Leaf-scan loop (`§2`)**: `pass1LeafScanLoopProg` sweeps a leaf-node-monotone item buffer once,
   collecting the first `leafN P` items of each leaf via `pass1LeafCollectProg` (finalizing its
   `leafSubBitOff` subset rank and `DynamicMatching.matching` slot codes on the `leafN P`-th item)
   and routing each remaining item upward via `pass1InnerOverflowProg`, with
   `RealizesBounded .exact` (`work = 0`) and amortized cost
   `(294 + pass1EdgeCost P P.depth) * len + 278 * (subtreeCount P lvl0 P.depth * P.nFloor P.depth)`.

## Main definitions

* `SubtreeRebuild.SubtreeLoadReady`: post-sampling load-window and per-node ID-injectivity predicate
  for a subtree rooted at `(lvl0, u₀)` (requiring only `card ≤ P.nHigh 1` at `lvl0 = 1`, with no
  separate level-`1` lower bound beyond the level-`2` child bounds).
* `SubtreeRebuild.pass1EdgeCost`: per-overflow upward-step cost
  `idCompressorCostBound P j P.cap + routerRoundCostBound P (j - 1) P.cap`.
* `SubtreeRebuild.pass1CoordTuple`: `6`-field item record holding level-`j` coordinates, a slot
  code in `f1`, and preserved `(oldCode, highVal)` tags.
* `SubtreeRebuild.pass1LeafPlaced`, `SubtreeRebuild.Pass1LeafDone`: placed index set of a leaf and
  its finalized `leafSubBitOff` and item-tuple predicate.
* `SubtreeRebuild.Pass1LeafScanEnv`, `SubtreeRebuild.encPass1LeafScanEnv`: `48`-word runtime
  environment for `pass1LeafScanLoopProg` and its faithful register encoding.
* `SubtreeRebuild.pass1LeafScanLoopProg`, `SubtreeRebuild.Pass1LeafScanPre`,
  `SubtreeRebuild.Pass1LeafScanPost`: leaf-scan loop, non-exposed safety domain, and postcondition.

## Main results

* `SubtreeRebuild.Pass1LeafDone.congr`: congruence of `Pass1LeafDone` under agreement on the leaf's
  `leafSubBitOff` slice and placed item records.
* `SubtreeRebuild.pass1_waitRow_in_region`, `SubtreeRebuild.pass1_readItem_step`: waiting-list row
  bounds and bundled `readItemTupleGenProg` safety, `f1`-offset, result, state, and framed-triple
  facts.
* `SubtreeRebuild.canonUnplacedDown_congr`, `SubtreeRebuild.canonUnplacedDown_succ_eq`,
  `SubtreeRebuild.SubtreeLoadReady.fiber_id_inj`, `SubtreeRebuild.SubtreeLoadReady.len_le_nHigh`:
  index-rewriting, ID-injectivity, and length-bound lemmas.
* `SubtreeRebuild.canonUnplacedDown_fiber_card`: exact placed-fiber and overflow-fiber
  cardinalities.
* `SubtreeRebuild.realizesBounded_pass1LeafScanLoop`, `SubtreeRebuild.pass1LeafScan_spec`: exact
  realization (`work = 0`) and amortized pre-forest `Memory.FramedTriple` for
  `pass1LeafScanLoopProg`.

## Implementation notes

`pass1LeafScan_spec` requires only `U ≤ 2 ^ w` (no `V ≤ 2 ^ w`) on its `Memory.FramedTriple`;
instantiating `RealizesBounded` on a word-bounded `Pass1LeafScanEnv` still needs `V ≤ 2 ^ w` solely
for `lg.ls.leafSlotsBaseOff`. At `lvl0 = 1`, `SubtreeLoadReady` requires no separate `P.nLow 1`
lower bound beyond the level-`2` child lower bounds, so relaxed root-rebuild sizes below
`P.nLow 1` work unchanged. The sibling `Pass1Scan.lean` module
publicly re-exports this module and checks `realizesBounded_pass1LeafScanLoop` alongside the
single-level inner-scan witnesses.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Section 1: Pure `canonUnplacedDown` Cardinalities and Shared Pass-1 Helpers -/

/-- Post-sampling load-window and per-node ID-injectivity invariants on the subtree rooted at
`(lvl0, u₀)`. At `lvl0 = 1`, only the upper bound `P.nHigh 1` is required; the level-`2` child
lower bounds suffice for Pass-1 root-capacity accounting. -/
structure SubtreeLoadReady (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (hlvl0_d : lvl0 ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) : Prop where
  /-- When `lvl0 = 1`, the root subtree holds at most `P.nHigh 1` active keys. -/
  lvl1_le_high : lvl0 = 1 → (g.activeAt S lvl0 hlvl0_d u₀).card ≤ P.nHigh 1
  /-- Every subtree node at level `2 ≤ j ≤ P.depth` lies within `[P.nLow j, P.nHigh j]`. -/
  node_bounds : ∀ j, 2 ≤ j → ∀ (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    P.InSubtree lvl0 u₀ j v →
    P.nLow j ≤ (g.activeAt S j hj v).card ∧ (g.activeAt S j hj v).card ≤ P.nHigh j
  /-- Level-`j` compressed IDs are injective on every subtree node at level `2 ≤ j ≤ P.depth`. -/
  id_inj : ∀ j (h2 : 2 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    P.InSubtree lvl0 u₀ j v →
    Set.InjOn (g.idAt j (Nat.one_le_of_lt h2) hj) (g.activeAt S j hj v)

/-- Per-overflow upward coordinate-step cost bound at level `j` (`2 ≤ j ≤ P.depth`). -/
@[expose] def pass1EdgeCost (P : TreeSchedule) (j : ℕ) : ℕ :=
  idCompressorCostBound P j P.cap + routerRoundCostBound P (j - 1) P.cap

/-- Six-field item record storing the level-`j` coordinates `(id, quot, node)` of `x`, slot code
`code` in `f1`, and preserved `(oldCode, highVal)` tags in `(f4, f5)`. -/
@[expose] noncomputable def pass1CoordTuple {P : TreeSchedule} (g : P.SeedAssignment) (j : ℕ)
    (h1 : 1 ≤ j) (hj : j ≤ P.depth) (x : Fin P.paddedUniv)
    (code oldCode highVal : ℕ) : ItemTuple :=
  ⟨(g.idAt j h1 hj x).val, code, (g.quotAt j h1 hj x).val, (g.nodeAt j hj x).val, oldCode, highVal⟩

/-- Indices in `Fin len` routed to leaf `uVal` and placed at the leaf level (not in
`canonUnplacedDown P g xk 1`). -/
@[expose] noncomputable def pass1LeafPlaced {P : TreeSchedule} (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (uVal : ℕ) : Finset (Fin len) :=
  Finset.univ.filter fun k =>
    (g.nodeAt P.depth le_rfl (xk k)).val = uVal ∧
      k ∉ canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)

/-- Finalized Pass-1 state of relative leaf `r` (global index
`subtreeBase P lvl0 subRoot P.depth + r`): its placed ID set has size `leafN P`, its
`leafSubBitOff` slice encodes `subsetEquiv`, and every placed item carries its packed
`DynamicMatching.matching` slot code with leaf coordinates and original tags. -/
structure Pass1LeafDone {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot r : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The placed leaf-ID image has exact cardinality `leafN P`. -/
  card_eq :
    ((pass1LeafPlaced g xk
        (subtreeBase (canonicalSchedule h) lvl0 subRoot (canonicalSchedule h).depth + r)).image
      (fun k => (g.idAt (canonicalSchedule h).depth
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl (xk k) :
        Fin (leafU (canonicalSchedule h))))).card = leafN (canonicalSchedule h)
  /-- The leaf's `leafSubBitOff` slice holds the `subsetEquiv` rank of its placed ID set. -/
  subIdx_eq :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let uVal := subtreeBase P lvl0 subRoot P.depth + r
    let LP := pass1LeafPlaced g xk uVal
    let idOf : Fin len → Fin (leafU P) :=
      fun k => g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)
    readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv uVal) (leafSubBitsOf P) w mem =
      (Cslib.BitString.subsetEquiv (leafU P) (leafN P) ⟨LP.image idOf, card_eq⟩).val
  /-- Every placed item holds leaf coordinates, its packed matching slot code, and original tags. -/
  item_eq :
    let P := canonicalSchedule h
    let uVal := subtreeBase P lvl0 subRoot P.depth + r
    let LP := pass1LeafPlaced g xk uVal
    let idOf : Fin len → Fin (leafU P) :=
      fun k => g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)
    ∀ (k : Fin len) (hk : k ∈ LP),
      let b := DynamicMatching.matching scheme (LP.image idOf) card_eq.le
        ⟨idOf k, Finset.mem_image_of_mem idOf hk⟩
      readItemTuple (canonicalItemBuf h w base) mem k.val =
        pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)
          (packSlotCode (P.idBits lvl0 / 4) P.depth r b.val) (oldCode k) (highVal k)

/-- Transport `Pass1LeafDone` across any memory update preserving the leaf's `leafSubBitOff` slice
and the item tuples of all its placed indices. -/
theorem Pass1LeafDone.congr {U V n R p_min q_min p_max q_max len w base lvl0 subRoot r : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {mem mem' : ℕ → ℕ}
    (hd : Pass1LeafDone h w base lvl0 subRoot r scheme g xk oldCode highVal mem)
    (hsub :
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      let uVal := subtreeBase P lvl0 subRoot P.depth + r
      readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv uVal) (leafSubBitsOf P) w mem' =
        readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv uVal) (leafSubBitsOf P) w mem)
    (hitem :
      let P := canonicalSchedule h
      let buf := canonicalItemBuf h w base
      ∀ k ∈ pass1LeafPlaced g xk (subtreeBase P lvl0 subRoot P.depth + r),
        readItemTuple buf mem' k.val = readItemTuple buf mem k.val) :
    Pass1LeafDone h w base lvl0 subRoot r scheme g xk oldCode highVal mem' :=
  ⟨hd.card_eq, hsub.trans hd.subIdx_eq, fun k hk => (hitem k hk).trans (hd.item_eq k hk)⟩

/-- The entire level-`j` waiting-list array (`2 ≤ j ≤ P.depth`) ends at or before
`waitBaseOffOf P N` for every `N > j` (in particular `metaRegionOffOf P` at `N = P.depth + 1`). -/
private theorem pass1_waitLevel_end_le (P : TreeSchedule) {j N : ℕ} (h2 : 2 ≤ j) (hj : j ≤ P.depth)
    (hjN : j < N) :
    waitBaseOffOf P j + P.numNodes j * nodeWaitSliceBits P j ≤ waitBaseOffOf P N := by
  have hnn := P.numNodes_pos j
  have hend : waitBaseOffOf P j + (P.numNodes j - 1) * nodeWaitSliceBits P j +
      nodeWaitSliceBits P j ≤ waitBaseOffOf P N :=
    waitSlice_end_le P 0 0 h2 hj hjN ⟨P.numNodes j - 1, Nat.sub_lt hnn Nat.one_pos⟩
  rwa [Nat.add_assoc, ← Nat.succ_mul, show (P.numNodes j - 1).succ = P.numNodes j by omega] at hend

/-- Preserve both `MinimapTablesRep` and `ChooseTabRep` whenever all bitstream slices ending at or
before `descBaseOffOf P` are unchanged. -/
private theorem pass1_tables_congr {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {mem mem' : ℕ → ℕ}
    (htab : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme mem)
    (hch : ChooseTabRep (canonicalTreeLayout h w base).mm (canonicalTreeLayout h w base).mmRep
      (chooseTabOffOf (canonicalSchedule h)) mem)
    (hframe : ∀ off wd, off + wd ≤ descBaseOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem) :
    MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme mem' ∧
    ChooseTabRep (canonicalTreeLayout h w base).mm (canonicalTreeLayout h w base).mmRep
      (chooseTabOffOf (canonicalSchedule h)) mem' := by
  let P := canonicalSchedule h
  let mm := canonicalMinimapEnv P 0 0
  let rl := canonicalMinimapReplaceLayout P
  have hel : elemTabOffOf P ≤ descBaseOffOf P :=
    (Nat.le_add_right (elemTabOffOf P) _).trans
      ((Nat.le_add_right (mmActOffOf P) _).trans (Nat.le_add_right (mmBufOffOf P) _))
  have hlkp : mmLookupEndOff mm ≤ elemTabOffOf P :=
    (Nat.le_add_right (mmLookupEndOff mm) _).trans
      ((Nat.le_add_right (mmTransMetaOff mm rl) _).trans
        ((Nat.le_add_right (mmRelocOff mm rl) _).trans (Nat.le_add_right (chooseTabOffOf P) _)))
  exact ⟨htab.congr fun _ _ _ hhi => hframe _ _ (hhi.trans (hlkp.trans hel)),
    hch.congr fun _ _ _ hhi => hframe _ _ (hhi.trans hel)⟩

/-- Index-congruence lemma for `canonUnplacedDown` absorbing its dependent bound proof. -/
theorem canonUnplacedDown_congr {P : TreeSchedule} (g : P.SeedAssignment) {len r₁ r₂ : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (hr : r₁ = r₂) (h₁ : r₁ ≤ P.depth) (h₂ : r₂ ≤ P.depth) :
    canonUnplacedDown P g xk r₁ h₁ = canonUnplacedDown P g xk r₂ h₂ := by
  subst hr
  rfl

/-- Unfold one step of `canonUnplacedDown` at an explicit level `j = P.depth - rem`. -/
theorem canonUnplacedDown_succ_eq {P : TreeSchedule} (g : P.SeedAssignment) {len rem j : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (hrem : rem + 1 ≤ P.depth) (hj : j ≤ P.depth)
    (hm : P.depth - rem = j) :
    canonUnplacedDown P g xk (rem + 1) hrem =
      (canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)).filter fun k =>
        P.tableCap j ≤
          ((canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)).filter fun i =>
            g.nodeAt j hj (xk i) = g.nodeAt j hj (xk k)).orderedRank k := by
  subst hm
  rfl

private theorem card_filter_orderedRank_lt {α : Type*} [LinearOrder α] (s : Finset α) {c : ℕ}
    (hc : c ≤ s.card) : (s.filter fun x => s.orderedRank x < c).card = c := by
  have himg : (s.filter fun x => s.orderedRank x < c).image s.orderedRank = Finset.range c := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨x, ⟨_, hlt⟩, rfl⟩
      exact hlt
    · intro hr
      obtain ⟨x, hx, hrx⟩ := Finset.mem_image.mp
        ((Finset.image_orderedRank s).symm ▸ Finset.mem_range.mpr (hr.trans_le hc))
      exact ⟨x, ⟨hx, hrx.symm ▸ hr⟩, hrx⟩
  have hc' := congrArg Finset.card himg
  rwa [Finset.card_image_of_injOn ((Finset.orderedRank_strictMonoOn s).injOn.mono
    (Finset.coe_subset.mpr (Finset.filter_subset _ _))), Finset.card_range] at hc'

private theorem orderEmbOfFin_orderedRank {α : Type*} [LinearOrder α] {s : Finset α} {n : ℕ}
    (hs : s.card = n) {x : α} (hx : x ∈ s) (hr : s.orderedRank x < n) :
    s.orderEmbOfFin hs ⟨s.orderedRank x, hr⟩ = x := by
  let f : Fin n → Fin n := fun i =>
    ⟨s.orderedRank (s.orderEmbOfFin hs i),
      (Finset.mem_range.mp (Finset.image_orderedRank s ▸
        Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem s hs i))).trans_eq hs⟩
  have hf_mono : StrictMono f := fun a b hab =>
    Finset.orderedRank_strictMonoOn s (Finset.orderEmbOfFin_mem s hs a)
      (Finset.orderEmbOfFin_mem s hs b) ((s.orderEmbOfFin hs).strictMono hab)
  have hf_id : f = id :=
    (Finset.orderEmbOfFin_unique (Finset.card_fin n) (fun _ => Finset.mem_univ _) hf_mono).trans
      (Finset.orderEmbOfFin_unique (Finset.card_fin n) (fun _ => Finset.mem_univ _)
        strictMono_id).symm
  exact (Finset.orderedRank_strictMonoOn s).injOn (Finset.orderEmbOfFin_mem s hs _) hx
    (congrArg Fin.val (congrFun hf_id ⟨s.orderedRank x, hr⟩))

/-- Every element of a listing of `g.activeAt S lvl0 hlvl0_d u₀` lies in `S`, routes to `u₀` at
`lvl0`, and routes inside `P.InSubtree lvl0 u₀` at every descendant level `lvl0 ≤ j ≤ P.depth`. -/
private theorem xk_nodeAt_inSubtree {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 j len : ℕ} {hlvl0_d : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (h0j : lvl0 ≤ j) (hj : j ≤ P.depth) (k : Fin len) :
    xk k ∈ S ∧ g.nodeAt lvl0 hlvl0_d (xk k) = u₀ ∧
      P.InSubtree lvl0 u₀ j (g.nodeAt j hj (xk k)) := by
  have hm : xk k ∈ g.activeAt S lvl0 hlvl0_d u₀ :=
    hxk_img ▸ Finset.mem_image_of_mem xk (Finset.mem_univ k)
  obtain ⟨hS, hn⟩ := Finset.mem_filter.mp hm
  exact ⟨hS, hn, h0j, (g.ancestorAt_nodeAt h0j hj (xk k)).trans hn⟩

/-- Pointwise injectivity of level-`j` compressed IDs within any shared level-`j` node of an
injective listing of `g.activeAt S lvl0 hlvl0_d u₀`. -/
theorem SubtreeLoadReady.fiber_id_inj {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 j len : ℕ} {hlvl0_d : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hload : SubtreeLoadReady P g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (h0j : lvl0 ≤ j) (h2 : 2 ≤ j) (hj : j ≤ P.depth) {i₁ i₂ : Fin len}
    (hn : g.nodeAt j hj (xk i₁) = g.nodeAt j hj (xk i₂))
    (hid : g.idAt j (Nat.one_le_of_lt h2) hj (xk i₁) =
      g.idAt j (Nat.one_le_of_lt h2) hj (xk i₂)) : i₁ = i₂ := by
  obtain ⟨hS₁, -, hin₁⟩ := xk_nodeAt_inSubtree hxk_img h0j hj i₁
  obtain ⟨hS₂, -, -⟩ := xk_nodeAt_inSubtree hxk_img h0j hj i₂
  exact hxk_inj (hload.id_inj j h2 hj _ hin₁
    (Finset.mem_filter.mpr ⟨hS₁, rfl⟩) (Finset.mem_filter.mpr ⟨hS₂, hn.symm⟩) hid)

/-- An injective listing of `g.activeAt S lvl0 hlvl0_d u₀` has length at most `P.nHigh lvl0` for
every `1 ≤ lvl0 ≤ P.depth`. -/
theorem SubtreeLoadReady.len_le_nHigh {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len : ℕ} {hlvl0_d : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hload : SubtreeLoadReady P g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (h1 : 1 ≤ lvl0) : len ≤ P.nHigh lvl0 := by
  have hlen : len = (g.activeAt S lvl0 hlvl0_d u₀).card := by
    rw [← hxk_img, Finset.card_image_of_injective _ hxk_inj, Finset.card_fin]
  rw [hlen]
  rcases Nat.eq_or_lt_of_le h1 with rfl | h2
  · exact hload.lvl1_le_high rfl
  · exact (hload.node_bounds lvl0 h2 hlvl0_d u₀ (P.inSubtree_refl u₀)).2

private theorem sum_children_overflow {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {j len : ℕ} {xk : Fin len → Fin P.paddedUniv}
    (U : Finset (Fin len)) (hlt : j < P.depth) (v : Fin (P.numNodes j))
    (hch : ∀ b : Fin (2 ^ P.branchBits j),
      (U.filter fun i => g.nodeAt (j + 1) hlt (xk i) = P.childNodeEquiv j (v, b)).card +
        P.nLow (j + 1) = (g.activeAt S (j + 1) hlt (P.childNodeEquiv j (v, b))).card) :
    (U.filter fun i => g.nodeAt j hlt.le (xk i) = v).card +
      P.branchFactor j * P.nLow (j + 1) = (g.activeAt S j hlt.le v).card := by
  have hfib : (U.filter fun i => g.nodeAt j hlt.le (xk i) = v).card =
      ∑ b : Fin (2 ^ P.branchBits j),
        (U.filter fun i => g.nodeAt (j + 1) hlt (xk i) = P.childNodeEquiv j (v, b)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun i => P.childBranch j (g.nodeAt (j + 1) hlt (xk i)))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => congrArg Finset.card (Finset.ext fun i => ?_)
    simp only [Finset.mem_filter]
    have hp := g.parentNode_nodeAt hlt (xk i)
    refine ⟨fun ⟨⟨hi, hv⟩, hb⟩ => ⟨hi, ?_⟩, fun ⟨hi, hc⟩ => ⟨⟨hi, ?_⟩, ?_⟩⟩
    · rw [← hv, ← hp, ← hb, P.childNodeEquiv_parent_branch]
    · rw [← hp, hc, P.parentNode_childNodeEquiv]
    · rw [hc, P.childBranch_childNodeEquiv]
  have hact :=
    TreeSchedule.TreeState.activeAt_filter_card_eq_sum_children g S hlt v (fun _ => True)
  simp only [Finset.filter_true] at hact
  have hconst : P.branchFactor j * P.nLow (j + 1) =
      ∑ _b : Fin (2 ^ P.branchBits j), P.nLow (j + 1) := by
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, TreeSchedule.branchFactor]
  rw [hfib, hconst, ← Finset.sum_add_distrib, hact]
  exact Finset.sum_congr rfl fun b _ => hch b

private theorem split_unplaced_fiber {P : TreeSchedule} {g : P.SeedAssignment}
    {len rem j actCard : ℕ} {xk : Fin len → Fin P.paddedUniv}
    (hrem : rem + 1 ≤ P.depth) (h2 : 2 ≤ j) (hj : j ≤ P.depth) (hm : P.depth - rem = j)
    (v : Fin (P.numNodes j)) (hlo : P.nLow j ≤ actCard) (hhi : actCard ≤ P.nHigh j)
    (hF : ((canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)).filter fun i =>
        g.nodeAt j hj (xk i) = v).card + (P.nLow j - P.tableCap j) = actCard) :
    let U := canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)
    let U' := canonUnplacedDown P g xk (rem + 1) hrem
    (U.filter fun i => g.nodeAt j hj (xk i) = v ∧ i ∉ U').card = P.tableCap j ∧
    (U'.filter fun i => g.nodeAt j hj (xk i) = v).card + P.nLow j = actCard ∧
    (U'.filter fun i => g.nodeAt j hj (xk i) = v).card ≤ P.waitCap j := by
  intro U U'
  set F := U.filter fun i => g.nodeAt j hj (xk i) = v
  change F.card + (P.nLow j - P.tableCap j) = actCard at hF
  have htc_le := P.tableCap_le_nLow h2 hj
  have hsub := P.nHigh_sub_nLow (Nat.one_le_of_lt h2) hj
  have hmem (i : Fin len) (hi : i ∈ U) (hn : g.nodeAt j hj (xk i) = v) :
      i ∈ U' ↔ P.tableCap j ≤ F.orderedRank i := by
    dsimp only [U', F, U] at hi ⊢
    rw [canonUnplacedDown_succ_eq g xk hrem hj hm, Finset.mem_filter, hn]
    exact and_iff_right hi
  have hpl : (U.filter fun i => g.nodeAt j hj (xk i) = v ∧ i ∉ U') =
      F.filter fun i => F.orderedRank i < P.tableCap j := Finset.ext fun i => by
    simp only [F, Finset.mem_filter, ← Nat.not_le]
    exact ⟨fun ⟨h1, h2', h3⟩ => ⟨⟨h1, h2'⟩, mt (hmem i h1 h2').mpr h3⟩,
      fun ⟨⟨h1, h2'⟩, h3⟩ => ⟨h1, h2', mt (hmem i h1 h2').mp h3⟩⟩
  have hov : (U'.filter fun i => g.nodeAt j hj (xk i) = v) =
      F.filter fun i => ¬ F.orderedRank i < P.tableCap j := Finset.ext fun i => by
    simp only [F, Finset.mem_filter, Nat.not_lt]
    exact ⟨fun ⟨h1, h2'⟩ =>
        let hu := canonUnplacedDown_antitone P g xk (Nat.le_succ rem) hrem h1
        ⟨⟨hu, h2'⟩, (hmem i hu h2').mp h1⟩,
      fun ⟨⟨h1, h2'⟩, h3⟩ => ⟨(hmem i h1 h2').mpr h3, h2'⟩⟩
  have hpc := card_filter_orderedRank_lt F (by omega : P.tableCap j ≤ F.card)
  have hsp := Finset.card_filter_add_card_filter_not (s := F)
    (p := fun i => F.orderedRank i < P.tableCap j)
  rw [hpl, hov]
  omega

/-- Exact placed-fiber cardinality (`P.tableCap j`), overflow-fiber identity
(`card + P.nLow j = (g.activeAt S j hj v).card`), and `P.waitCap j` bound for every subtree node
at level `2 ≤ j ≤ P.depth`. -/
theorem canonUnplacedDown_fiber_card {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len : ℕ} {hlvl0_d : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hload : SubtreeLoadReady P g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j))
    (hv : P.InSubtree lvl0 u₀ j v) :
    let hrem : P.depth - j + 1 ≤ P.depth :=
      Nat.succ_le_of_lt (Nat.sub_lt (Nat.zero_lt_two.trans_le P.two_le_depth)
        (Nat.zero_lt_two.trans_le h2))
    let U := canonUnplacedDown P g xk (P.depth - j) (Nat.sub_le _ _)
    let U' := canonUnplacedDown P g xk (P.depth - j + 1) hrem
    (U.filter fun i => g.nodeAt j hj (xk i) = v ∧ i ∉ U').card = P.tableCap j ∧
    (U'.filter fun i => g.nodeAt j hj (xk i) = v).card + P.nLow j = (g.activeAt S j hj v).card ∧
    (U'.filter fun i => g.nodeAt j hj (xk i) = v).card ≤ P.waitCap j := by
  suffices hmain : ∀ rem (hrem : rem + 1 ≤ P.depth) m (h2m : 2 ≤ m) (hm : m ≤ P.depth),
      P.depth - rem = m → ∀ u : Fin (P.numNodes m), P.InSubtree lvl0 u₀ m u →
      let U := canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)
      let U' := canonUnplacedDown P g xk (rem + 1) hrem
      (U.filter fun i => g.nodeAt m hm (xk i) = u ∧ i ∉ U').card = P.tableCap m ∧
      (U'.filter fun i => g.nodeAt m hm (xk i) = u).card + P.nLow m =
        (g.activeAt S m hm u).card ∧
      (U'.filter fun i => g.nodeAt m hm (xk i) = u).card ≤ P.waitCap m from
    hmain (P.depth - j) _ j h2 hj (Nat.sub_sub_self hj) v hv
  intro rem
  induction rem with
  | zero =>
    intro hrem m h2m hm heq u hu
    obtain rfl : m = P.depth := heq.symm
    obtain ⟨hlo, hhi⟩ := hload.node_bounds P.depth h2m le_rfl u hu
    have himg : (Finset.univ.filter fun i => g.nodeAt P.depth le_rfl (xk i) = u).image xk =
        g.activeAt S P.depth le_rfl u := Finset.ext fun x => by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        TreeSchedule.SeedAssignment.mem_activeAt_iff]
      refine ⟨fun ⟨i, hni, hxi⟩ => hxi ▸ ⟨(xk_nodeAt_inSubtree hxk_img hu.1 le_rfl i).1, hni⟩,
        fun ⟨hxS, hxn⟩ => ?_⟩
      obtain ⟨h0d, hanc⟩ := hu
      have hxA : x ∈ Finset.univ.image xk := hxk_img.symm ▸ Finset.mem_filter.mpr
        ⟨hxS, (g.ancestorAt_nodeAt h0d le_rfl x).symm.trans (hxn.symm ▸ hanc)⟩
      obtain ⟨i, -, hxi⟩ := Finset.mem_image.mp hxA
      exact ⟨i, hxi.symm ▸ hxn, hxi⟩
    have htc : P.tableCap P.depth = P.nLow P.depth := by
      rw [TreeSchedule.tableCap, ite_eq_right (Nat.ne_of_gt P.two_le_depth),
        ite_eq_right (Nat.lt_irrefl _)]
    refine split_unplaced_fiber hrem h2m hm heq u hlo hhi ?_
    rw [htc, Nat.sub_self, Nat.add_zero, ← himg, Finset.card_image_of_injective _ hxk_inj]
    rfl
  | succ r ih =>
    intro hrem m h2m hm heq u hu
    have hlt : m < P.depth := by omega
    obtain ⟨hlo, hhi⟩ := hload.node_bounds m h2m hm u hu
    obtain ⟨h0m, hanc⟩ := hu
    have hsum := sum_children_overflow (S := S)
      (canonUnplacedDown P g xk (r + 1) (Nat.le_of_succ_le hrem)) hlt u fun b => by
        have hch_in : P.InSubtree lvl0 u₀ (m + 1) (P.childNodeEquiv m (u, b)) :=
          ⟨Nat.le_succ_of_le h0m, by
            rw [P.ancestorAt_succ h0m, P.parentNode_childNodeEquiv, hanc]⟩
        obtain ⟨-, hov, -⟩ := ih (Nat.le_of_succ_le hrem) (m + 1) (by omega) hlt (by omega) _ hch_in
        exact hov
    have htc := P.tableCap_add_branchFactor_mul_nLow_succ h2m hlt
    refine split_unplaced_fiber hrem h2m hm heq u hlo hhi ?_
    omega

private abbrev pass1PreMod {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : Set ℕ :=
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  Set.Ico base (base + scratchWords P w) ∪ Set.Ico sb (sb + packedWords (forestBitOffOf P) 1 w)

/-- Any contiguous level-`j` waiting-list row `[b, b + c)` with `b + c ≤ P.numNodes j`
(`2 ≤ j ≤ P.depth`) lies inside `[waitRegionOffOf P, metaRegionOffOf P)`. -/
theorem pass1_waitRow_in_region (P : TreeSchedule) {j b c : ℕ} (h2 : 2 ≤ j) (hj : j ≤ P.depth)
    (hbc : b + c ≤ P.numNodes j) :
    waitRegionOffOf P ≤ waitBaseOffOf P j + b * nodeWaitSliceBits P j ∧
    waitBaseOffOf P j + (b + c) * nodeWaitSliceBits P j ≤ metaRegionOffOf P :=
  ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
   (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbc) _).trans
     (pass1_waitLevel_end_le P h2 hj (Nat.lt_succ_of_le hj))⟩

private theorem leafSub_disj {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {u₁ u₂ : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)}
    (hne : u₁.val ≠ u₂.val) :
    let P := canonicalSchedule h
    let ls := (canonicalTreeLayout h w base).leafStageEnv
    leafSubBitOff ls u₁.val + leafSubBitsOf P ≤ leafSubBitOff ls u₂.val ∨
      leafSubBitOff ls u₂.val + leafSubBitsOf P ≤ leafSubBitOff ls u₁.val := by
  intro P ls
  have hp : (SubtreeSpace.nodeSpanWith h .seeds P.depth u₁.val .nodeMeta).port =
      (SubtreeSpace.nodeSpanWith h .seeds P.depth u₂.val .nodeMeta).port := by
    dsimp only [SubtreeSpace.nodeSpanWith]
    split_ifs <;> rfl
  obtain ⟨ho₁, hl₁⟩ := SubtreeSpace.nodeSpan_leaf_nodeMeta_eq h .seeds w base u₁
  obtain ⟨ho₂, hl₂⟩ := SubtreeSpace.nodeSpan_leaf_nodeMeta_eq h .seeds w base u₂
  have hd := Set.Ico_disjoint_Ico.mp (SubtreeSpace.nodeSpanWith_disjoint h (Or.inl rfl)
    P.two_le_depth le_rfl P.two_le_depth le_rfl u₁.isLt u₂.isLt
    (fun he => hne (Prod.mk.inj (Prod.mk.inj he).2).1) hp)
  dsimp only [P, ls] at hp hd ⊢
  rw [hp] at ho₁
  omega

/-- Bundle `ReadItemTuplePre`, the `f1`-field offset bound, the `Memory.spec 0` result and state
equations, and the cost-`12` `Memory.FramedTriple` for `readItemTupleGenProg (buf, k)`. -/
theorem pass1_readItem_step {w totalBits k : ℕ} {buf : ItemBufEnv} {s : Memory.State}
    (hval : ItemBufValid w totalBits (k + 1) buf s) :
    ReadItemTuplePre w (buf, k) s ∧
    itemSlotBitOff buf k + buf.fieldBits < totalBits ∧
    (Memory.spec 0).clientResult s (readItemTupleGenProg (buf, k)) = readItemTuple buf s.mem k ∧
    (Memory.spec 0).clientState s (readItemTupleGenProg (buf, k)) = s ∧
    Memory.FramedTriple w s (readItemTupleGenProg (buf, k)) 12 ∅
      (fun r t => r = readItemTuple buf s.mem k ∧ t = s) := by
  obtain ⟨hew, hfb_pos, hfb_w, hst, hbd, hfit, hfr⟩ := hval
  have hft := readItemTupleGenProg_framedTriple (e := buf) (idx := k) hew
    (lt_of_lt_of_le hfb_pos hfb_w) hst hbd hfr
  obtain ⟨r, t, hres, hst', -, -, hr, ht⟩ := hft.exists_eq
  have hpos : itemSlotBitOff buf k + buf.fieldBits < totalBits := by
    dsimp only [itemSlotBitOff]
    rw [Nat.succ_mul] at hbd
    omega
  exact ⟨⟨totalBits, hew, hfb_pos, hfb_w, hst, hbd, hfit, hfr⟩,
    hpos, hres.trans hr, hst'.trans ht, hft⟩

private theorem fiber_val_eq_node {P : TreeSchedule} (g : P.SeedAssignment) {len j : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (hj : j ≤ P.depth) (U : Finset (Fin len))
    (v : Fin (P.numNodes j)) :
    (U.filter fun i => (g.nodeAt j hj (xk i)).val = v.val) =
      U.filter fun i => g.nodeAt j hj (xk i) = v :=
  Finset.filter_congr fun _ _ => Fin.ext_iff.symm

/-! ## Section 2: Leaf-Scan Loop -/

/-- `48`-word runtime environment for `pass1LeafScanLoopProg`. -/
structure Pass1LeafScanEnv where
  /-- Leaf-group collection and finalization environment (`32` words). -/
  lg : LeafGroupEnv
  /-- Upward-step and waiting-list context (`10` words). -/
  sw : StepWaitCtx
  /-- Packed subtree-item buffer environment (`5` words). -/
  buf : ItemBufEnv
  /-- Root level `lvl0` of the rebuilt subtree. -/
  lvl0 : ℕ
  deriving DecidableEq

/-- Faithful `48`-word register encoding of `Pass1LeafScanEnv`. -/
word_enc_structure encPass1LeafScanEnv : Pass1LeafScanEnv where
  lg : encLeafGroupEnv, sw : encStepWaitCtx, buf : encItemBufEnv, lvl0 : wordWords

instance : WordEncoding Pass1LeafScanEnv := ⟨48, encPass1LeafScanEnv⟩

private abbrev Pass1LeafState := (ℕ × ℕ) × (ℕ × ℕ)

private def pass1LeafScanStepProg : Pass1LeafScanEnv × Pass1LeafState → Memory.Prog Pass1LeafState
  | (e, ((k, curU), (placedU, extCur))) => do
    let it ← readItemTupleGenProg (e.buf, k)
    let p0 ← resetCursorProg ((it.f3, curU), placedU)
    if p0 < e.lg.ls.mm.nLeaf then
      pass1LeafCollectProg ⟨e.lg, it.f3 - e.lg.baseU, p0, it.f0, k⟩
      pure ((k + 1, it.f3), (p0 + 1, extCur))
    else
      let ext' ← pass1InnerOverflowProg ⟨e.sw, e.buf, e.lg.qB, e.lvl0, e.sw.depth, extCur, k, it⟩
      pure ((k + 1, it.f3), (p0 + 1, ext'))

private def Pass1LeafScanStepPre (w : ℕ) :
    Pass1LeafScanEnv × Pass1LeafState → Memory.State → Prop
  | (e, ((k, curU), (placedU, extCur))), s =>
    let it := (Memory.spec 0).clientResult s (readItemTupleGenProg (e.buf, k))
    let s₁ := (Memory.spec 0).clientState s (readItemTupleGenProg (e.buf, k))
    let p0 := (Memory.spec 0).clientResult s₁ (resetCursorProg ((it.f3, curU), placedU))
    let s₂ := (Memory.spec 0).clientState s₁ (resetCursorProg ((it.f3, curU), placedU))
    ReadItemTuplePre w (e.buf, k) s ∧
    Fits w (k + 1) ∧
    Fits w (p0 + 1) ∧
    (p0 < e.lg.ls.mm.nLeaf →
      e.lg.baseU ≤ it.f3 ∧
      Pass1LeafCollectPre w ⟨e.lg, it.f3 - e.lg.baseU, p0, it.f0, k⟩ s₂) ∧
    (¬ p0 < e.lg.ls.mm.nLeaf →
      Pass1InnerOverflowPre w ⟨e.sw, e.buf, e.lg.qB, e.lvl0, e.sw.depth, extCur, k, it⟩ s₂)

private theorem realizesBounded_pass1LeafScanStep :
    RealizesBounded .exact pass1LeafScanStepProg WordEncoding.encode WordEncoding.encode
      Pass1LeafScanStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readItemTupleGen, realizesBounded_resetCursor,
    realizesBounded_pass1LeafCollect, realizesBounded_pass1InnerOverflow]
  all_goals
    rcases d with ⟨e, ⟨⟨k, curU⟩, ⟨placedU, extCur⟩⟩⟩
    obtain ⟨hrd, hk1, hp1, hlt, hge⟩ := h
    dsimp only at *
    first
    | assumption
    | (obtain ⟨hble, hcol⟩ := hlt (by omega)
       assumption)
    | exact hge (by omega)

private def pass1LeafScanRawProg :
    (Pass1LeafScanEnv × Pass1LeafState) × ℕ → Memory.Prog Pass1LeafState :=
  fun ((e, st), fuel) => iterate pass1LeafScanStepProg e fuel st

private theorem realizesBounded_pass1LeafScanRaw :
    RealizesBounded .exact pass1LeafScanRawProg
      (WordEncoding.encode (α := (Pass1LeafScanEnv × Pass1LeafState) × ℕ))
      (WordEncoding.encode (α := Pass1LeafState))
      (fun w ((e, st), fuel) s =>
        iterationSafe pass1LeafScanStepProg Pass1LeafScanStepPre w e fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ (WordEncoding.encode (α := Pass1LeafScanEnv))
    (WordEncoding.encode (α := Pass1LeafState)) realizesBounded_pass1LeafScanStep
    fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ _ => by
      dsimp only [pass1LeafScanStepProg]
      rw [memoryCost_bind', memoryCost_bind']
      refine (Nat.le_trans ?_ (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)
      split_ifs
      · rw [memoryCost_bind']
        exact (one_le_memoryCost_pass1LeafCollect _ _).trans (Nat.le_add_right _ _)
      · rw [memoryCost_bind']
        exact (one_le_memoryCost_pass1InnerOverflow _ _).trans (Nat.le_add_right _ _)

/-- Sweep all `len` leaf-node-monotone items in `e.buf`, collecting and finalizing each leaf's
first `e.lg.ls.mm.nLeaf` items and pushing/routing every overflowing item upward. -/
def pass1LeafScanLoopProg : Pass1LeafScanEnv × ℕ → Memory.Prog Unit
  | (e, len) => do
    let _ ← pass1LeafScanRawProg ((e, ((0, 0), (0, 0))), len)
    pure ()

/-- Non-exposed safety domain for `pass1LeafScanLoopProg`, discharged by `pass1LeafScan_spec`. -/
def Pass1LeafScanPre (w : ℕ) : Pass1LeafScanEnv × ℕ → Memory.State → Prop
  | (e, len), s =>
    iterationSafe pass1LeafScanStepProg Pass1LeafScanStepPre w e len ((0, 0), (0, 0)) s

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass1LeafScanLoopProg`. -/
theorem realizesBounded_pass1LeafScanLoop :
    RealizesBounded .exact pass1LeafScanLoopProg WordEncoding.encode WordEncoding.encode
      Pass1LeafScanPre (fun _ _ => 0) := by
  realize [realizesBounded_pass1LeafScanRaw]
  rcases d with ⟨e, len⟩
  exact h

/-- Postcondition of `pass1LeafScan_spec` after sweeping all `len` items at the leaf level. -/
structure Pass1LeafScanPost {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (s₀ s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Seed, descriptor, and `clmul`-table invariants are preserved. -/
  ready : SeedsAndDescReady h w base g s'.mem
  /-- Every leaf in subtree `(lvl0, u₀)` is finalized with its `subsetEquiv` rank and slot codes. -/
  leaf_rep : ∀ r < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth,
    Pass1LeafDone h w base lvl0 u₀.val r scheme g xk oldCode highVal s'.mem
  /-- The subtree's leaf waiting-list row holds all `canonUnplacedDown ... 1` overflows. -/
  wait_row :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 u₀.val P.depth
    let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
    SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase P.depth b
      (subtreeCount P lvl0 P.depth) P.two_le_depth le_rfl
      (fun r => U₁.filter fun i => (g.nodeAt P.depth le_rfl (xk i)).val = b + r) len s'.mem
  /-- Every leaf-overflowing item holds level-`(depth - 1)` coordinates, `f1 = 0` when
  `lvl0 < depth` or its packed external slot code when `lvl0 = depth`, and original tags. -/
  ov_items :
    let P := canonicalSchedule h
    let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
    ∀ i ∈ U₁,
      readItemTuple (canonicalItemBuf h w base) s'.mem i.val =
        pass1CoordTuple g (P.depth - 1) (Nat.le_sub_of_add_le P.two_le_depth) (Nat.sub_le _ _)
          (xk i)
          (if lvl0 < P.depth then 0
           else packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 (U₁.orderedRank i))
          (oldCode i) (highVal i)
  /-- Every bitstream slice disjoint from the subtree leaf waiting-list row, every subtree leaf's
  `leafSubBitOff` slice, and `[workRadixArrOffOf P, workSubtreeItemsOffOf P + len * stride)` is
  unchanged from `s₀.mem`. -/
  outside_eq :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let b := subtreeBase P lvl0 u₀.val P.depth
    let c := subtreeCount P lvl0 P.depth
    ∀ off wd,
      (off + wd ≤ waitBaseOffOf P P.depth + b * nodeWaitSliceBits P P.depth ∨
        waitBaseOffOf P P.depth + (b + c) * nodeWaitSliceBits P P.depth ≤ off) →
      (∀ r < c,
        off + wd ≤ leafSubBitOff tl.leafStageEnv (b + r) ∨
          leafSubBitOff tl.leafStageEnv (b + r) + leafSubBitsOf P ≤ off) →
      (off + wd ≤ workRadixArrOffOf P ∨
        workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) ≤ off) →
      readBitsAt tl.mm.streamBase off wd w s'.mem = readBitsAt tl.mm.streamBase off wd w s₀.mem

private abbrev Pass1LeafOutside {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot len : ℕ)
    (mem₀ mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  let b := subtreeBase P lvl0 subRoot P.depth
  let c := subtreeCount P lvl0 P.depth
  ∀ off wd,
    (off + wd ≤ waitBaseOffOf P P.depth + b * nodeWaitSliceBits P P.depth ∨
      waitBaseOffOf P P.depth + (b + c) * nodeWaitSliceBits P P.depth ≤ off) →
    (∀ r < c,
      off + wd ≤ leafSubBitOff tl.leafStageEnv (b + r) ∨
        leafSubBitOff tl.leafStageEnv (b + r) + leafSubBitsOf P ≤ off) →
    (off + wd ≤ workRadixArrOffOf P ∨
      workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) ≤ off) →
    readBitsAt tl.mm.streamBase off wd w mem = readBitsAt tl.mm.streamBase off wd w mem₀

private structure Pass1LeafInvBody {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (s₀ : Memory.State)
    (k curU placedU extCur : ℕ) (s : Memory.State) : Prop where
  frontier_eq : s.frontier = s₀.frontier
  wf : Memory.WellFormed w s
  cursor : FiberCursorInv Finset.univ
    (fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val) k curU placedU
  ext_eq : extCur = pass1ExtCount lvl0 (canonicalSchedule h).depth
    (canonUnplacedDown (canonicalSchedule h) g xk 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)) k
  wait_row :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot P.depth
    let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
    SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase P.depth b
      (subtreeCount P lvl0 P.depth) P.two_le_depth le_rfl
      (fun r => U₁.filter fun i => (g.nodeAt P.depth le_rfl (xk i)).val = b + r) k s.mem
  leaf_done :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot P.depth
    ∀ r < subtreeCount P lvl0 P.depth,
      ((pass1LeafPlaced g xk (b + r)).filter fun i => i.val < k).card = leafN P →
      Pass1LeafDone h w base lvl0 subRoot r scheme g xk oldCode highVal s.mem
  leaf_open :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot P.depth
    ∀ r < subtreeCount P lvl0 P.depth,
      let LP := pass1LeafPlaced g xk (b + r)
      let cnt := (LP.filter fun i => i.val < k).card
      cnt < leafN P →
      (∀ i ∈ LP, readItemTuple (canonicalItemBuf h w base) s.mem i.val =
        pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i) 0
          (oldCode i) (highVal i)) ∧
      (0 < cnt → ∀ (hcard : LP.card = leafN P) (j : Fin (leafN P)), j.val < cnt →
        let i := LP.orderEmbOfFin hcard j
        readPairAt (canonicalTreeLayout h w base).mm.streamBase (workRadixArrOffOf P)
          (P.idBits P.depth) (ptrBitsOf P) w s.mem j.val =
          ((g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i)).val, i.val))
  ov_items :
    let P := canonicalSchedule h
    let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
    ∀ i ∈ U₁,
      readItemTuple (canonicalItemBuf h w base) s.mem i.val =
        if i.val < k then
          pass1CoordTuple g (P.depth - 1) (Nat.le_sub_of_add_le P.two_le_depth) (Nat.sub_le _ _)
            (xk i)
            (if lvl0 < P.depth then 0
             else packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 (U₁.orderedRank i))
            (oldCode i) (highVal i)
        else
          pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i) 0
            (oldCode i) (highVal i)
  outside_eq : Pass1LeafOutside h w base lvl0 subRoot len s₀.mem s.mem

private def Pass1LeafInv {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (s₀ : Memory.State) (k : ℕ) :
    Pass1LeafState → Memory.State → Prop
  | ((k', curU), (placedU, extCur)), s =>
    k' = k ∧ Pass1LeafInvBody h w base lvl0 subRoot scheme g xk oldCode highVal s₀
      k curU placedU extCur s

private theorem leaf_outside_below_alt {U V n R p_min q_min p_max q_max w base lvl0 len : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {mem₀ mem : ℕ → ℕ}
    (hctx : CanonicalPreForestCtx h w) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hout : Pass1LeafOutside h w base lvl0 u₀.val len mem₀ mem) :
    ∀ off wd, off + wd ≤ altSeedRegionOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem₀ := by
  intro off wd hhi
  have ro := canonical_region_order h
  have hbc := subtreeBase_add_count_le (canonicalSchedule h) hlvl0_d u₀
  have hw := (pass1_waitRow_in_region _ (canonicalSchedule h).two_le_depth le_rfl hbc).1
  have halt_s3 := ro.alt_w.trans (ro.w_m.trans ro.m_s3)
  have halt_arr := halt_s3.trans
    (ro.s3_l2.trans (ro.l2_lsh.trans (ro.lsh_lt_wth.le.trans hctx.wth_le_arr)))
  exact hout off wd (Or.inl (hhi.trans (ro.alt_w.trans hw)))
    (fun r hr => Or.inl (hhi.trans (halt_s3.trans
      (leaf_hdr_bounds h ⟨_, (Nat.add_lt_add_left hr _).trans_le hbc⟩).1)))
    (Or.inl (hhi.trans halt_arr))

private theorem mem_leaf_unplaced_iff {P : TreeSchedule} (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (k : Fin len) :
    k ∈ canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth) ↔
      leafN P ≤ (Finset.univ.filter fun i =>
        (g.nodeAt P.depth le_rfl (xk i)).val = (g.nodeAt P.depth le_rfl (xk k)).val).orderedRank
        k := by
  have h2 := P.two_le_depth
  have htc : P.tableCap P.depth = leafN P := by
    rw [TreeSchedule.tableCap, ite_eq_right (Nat.ne_of_gt P.two_le_depth),
      ite_eq_right (Nat.lt_irrefl _)]
    rfl
  rw [canonUnplacedDown_succ_eq g xk (Nat.one_le_of_lt h2) le_rfl (Nat.sub_zero _),
    Finset.mem_filter, htc, fiber_val_eq_node]
  exact and_iff_right (Finset.mem_univ k)

private theorem leaf_partial_eq_cur {P : TreeSchedule} {g : P.SeedAssignment} {len b r k : ℕ}
    {xk : Fin len → Fin P.paddedUniv}
    (hmono : Monotone fun i => (g.nodeAt P.depth le_rfl (xk i)).val)
    (hcard : (pass1LeafPlaced g xk (b + r)).card = leafN P) (hk : k < len)
    (hpos : 0 < ((pass1LeafPlaced g xk (b + r)).filter fun i => i.val < k).card)
    (hlt : ((pass1LeafPlaced g xk (b + r)).filter fun i => i.val < k).card < leafN P) :
    (g.nodeAt P.depth le_rfl (xk ⟨k, hk⟩)).val = b + r := by
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hpos
  obtain ⟨hi₁_lp, hi₁_lt⟩ := Finset.mem_filter.mp hi₁
  have hns : ¬ pass1LeafPlaced g xk (b + r) ⊆
      (pass1LeafPlaced g xk (b + r)).filter fun i => i.val < k :=
    fun hs => Nat.not_le_of_lt hlt (hcard ▸ Finset.card_le_card hs)
  obtain ⟨i₂, hi₂_lp, hi₂_not⟩ := Finset.not_subset.mp hns
  have hi₂_ge : k ≤ i₂.val := Nat.le_of_not_lt fun h => hi₂_not (Finset.mem_filter.mpr ⟨hi₂_lp, h⟩)
  obtain ⟨-, hn₁, -⟩ := Finset.mem_filter.mp hi₁_lp
  obtain ⟨-, hn₂, -⟩ := Finset.mem_filter.mp hi₂_lp
  have h1 := hmono (Fin.le_def.mpr hi₁_lt.le : i₁ ≤ ⟨k, hk⟩)
  have h2 := hmono (Fin.le_def.mpr hi₂_ge : ⟨k, hk⟩ ≤ i₂)
  exact le_antisymm (h2.trans_eq hn₂) (hn₁.symm.trans_le h1)

private theorem leaf_pref_card_of_lt {P : TreeSchedule} (g : P.SeedAssignment) {len k : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (hk : k < len)
    (hlt : (Finset.univ.filter fun i =>
      (g.nodeAt P.depth le_rfl (xk i)).val =
        (g.nodeAt P.depth le_rfl (xk ⟨k, hk⟩)).val).orderedRank ⟨k, hk⟩ < leafN P) :
    let u := (g.nodeAt P.depth le_rfl (xk ⟨k, hk⟩)).val
    let LP := pass1LeafPlaced g xk u
    let F := Finset.univ.filter fun i => (g.nodeAt P.depth le_rfl (xk i)).val = u
    (LP.filter fun i => i.val < k).card = F.orderedRank ⟨k, hk⟩ ∧
    LP.orderedRank ⟨k, hk⟩ = F.orderedRank ⟨k, hk⟩ := by
  intro u LP F
  have heq : LP.filter (fun i => i < (⟨k, hk⟩ : Fin len)) = F.filter (· < ⟨k, hk⟩) := by
    ext i
    simp only [LP, F, pass1LeafPlaced, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_leaf_unplaced_iff, Nat.not_le]
    refine ⟨fun ⟨⟨hn, _⟩, hi⟩ => ⟨hn, hi⟩, fun ⟨hn, hi⟩ => ⟨⟨hn, ?_⟩, hi⟩⟩
    rw [hn]
    exact (Finset.orderedRank_mono F hi.le).trans_lt hlt
  have h1 : (LP.filter fun i => i.val < k) = LP.filter (· < ⟨k, hk⟩) :=
    Finset.filter_congr fun _ _ => Iff.rfl
  exact ⟨congrArg Finset.card (h1.trans heq), congrArg Finset.card heq⟩

private theorem leaf_pref_card_skip {P : TreeSchedule} (g : P.SeedAssignment) {len u k : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (hk : k < len)
    (hnot : (⟨k, hk⟩ : Fin len) ∉ pass1LeafPlaced g xk u) :
    ((pass1LeafPlaced g xk u).filter fun i => i.val < k + 1).card =
      ((pass1LeafPlaced g xk u).filter fun i => i.val < k).card := by
  rw [Fin.card_filter_val_lt_succ hk, ite_eq_right hnot, Nat.add_zero]

private theorem leaf_fiber_stats {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len r : ℕ} {hlvl0_d : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hload : SubtreeLoadReady P g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hr : r < subtreeCount P lvl0 P.depth) :
    let b := subtreeBase P lvl0 u₀.val P.depth
    let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
    (pass1LeafPlaced g xk (b + r)).card = leafN P ∧
    (U₁.filter fun i => (g.nodeAt P.depth le_rfl (xk i)).val = b + r).card ≤
      P.waitCap P.depth := by
  intro b U₁
  have hbc := subtreeBase_add_count_le P hlvl0_d u₀
  let v : Fin (P.numNodes P.depth) := ⟨b + r, (Nat.add_lt_add_left hr b).trans_le hbc⟩
  have hv := (inSubtree_iff_range P u₀ v).mpr
    ⟨hlvl0_d, Nat.le_add_right b r, Nat.add_lt_add_left hr b⟩
  obtain ⟨hpl, -, hcap⟩ :=
    canonUnplacedDown_fiber_card hload hxk_inj hxk_img P.two_le_depth le_rfl v hv
  have h2 := P.two_le_depth
  have h0 := canonUnplacedDown_congr g xk (Nat.sub_self P.depth) (Nat.sub_le _ _) (Nat.zero_le _)
  have h1 := canonUnplacedDown_congr g xk (by omega : P.depth - P.depth + 1 = 1)
    (by omega) (Nat.one_le_of_lt h2)
  have htc : P.tableCap P.depth = leafN P := by
    rw [TreeSchedule.tableCap, ite_eq_right (Nat.ne_of_gt P.two_le_depth),
      ite_eq_right (Nat.lt_irrefl _)]
    rfl
  rw [h0, h1, htc] at hpl
  rw [h1, ← fiber_val_eq_node] at hcap
  exact ⟨(congrArg Finset.card (Finset.filter_congr fun _ _ =>
    and_congr_left fun _ => Fin.ext_iff.symm)).trans hpl, hcap⟩

private theorem leaf_cost_sum_le {len b c nF baseC nL : ℕ} (f : Fin len → ℕ)
    (hrng : ∀ i, b ≤ f i ∧ f i < b + c) :
    let trig := (Finset.univ.filter fun i : Fin len =>
      (Finset.univ.filter fun j => f j = f i).orderedRank i + 1 = nL).image Fin.val
    ∑ k ∈ Finset.range len, (baseC + if k ∈ trig then 278 * nF else 0) ≤
      baseC * len + 278 * (c * nF) := by
  intro trig
  set T := Finset.univ.filter fun i : Fin len =>
    (Finset.univ.filter fun j => f j = f i).orderedRank i + 1 = nL
  have hinj : Set.InjOn (fun i : Fin len => f i - b) T := fun i₁ h₁ i₂ h₂ heq => by
    dsimp only at heq
    have hf : f i₁ = f i₂ := by
      have := (hrng i₁).1
      have := (hrng i₂).1
      omega
    have hr₁ := (Finset.mem_filter.mp h₁).2
    have hr₂ := (Finset.mem_filter.mp h₂).2
    rw [← hf] at hr₂
    exact (Finset.orderedRank_strictMonoOn (Finset.univ.filter fun j => f j = f i₁)).injOn
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.symm⟩) (by omega)
  have hTc : T.card ≤ c := by
    rw [← Finset.card_image_of_injOn hinj, ← Finset.card_range c]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.sub_lt_left_of_lt_add (hrng i).1 (hrng i).2)
  have hfc : ((Finset.range len).filter (· ∈ trig)).card ≤ c :=
    ((Finset.card_le_card fun _ hx => (Finset.mem_filter.mp hx).2).trans
      Finset.card_image_le).trans hTc
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm len baseC,
    Nat.mul_left_comm _ 278 nF]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 278 (Nat.mul_le_mul_right nF hfc)) _

private theorem leaf_inv_step_collect {U V n R p_min q_min p_max q_max len w base lvl0 k
    curU placedU extCur : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {s₀ s s' : Memory.State}
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (hctx : CanonicalPreForestCtx h w)
    (hmono : Monotone fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val)
    (hLP_card : ∀ r < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth,
      (pass1LeafPlaced g xk (subtreeBase (canonicalSchedule h) lvl0 u₀.val
        (canonicalSchedule h).depth + r)).card = leafN (canonicalSchedule h))
    (hk : k < len)
    (hinv : Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
      k curU placedU extCur s)
    {rK p0 : ℕ} (hrK : rK < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth)
    (hnK : (g.nodeAt (canonicalSchedule h).depth le_rfl (xk ⟨k, hk⟩)).val =
      subtreeBase (canonicalSchedule h) lvl0 u₀.val (canonicalSchedule h).depth + rK)
    (hcur' : FiberCursorInv Finset.univ
      (fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val) (k + 1)
      (subtreeBase (canonicalSchedule h) lvl0 u₀.val (canonicalSchedule h).depth + rK) (p0 + 1))
    (hpref : ((pass1LeafPlaced g xk
      (subtreeBase (canonicalSchedule h) lvl0 u₀.val (canonicalSchedule h).depth + rK)).filter
      fun i => i.val < k).card = p0)
    (hk_lp : (⟨k, hk⟩ : Fin len) ∈ pass1LeafPlaced g xk
      (subtreeBase (canonicalSchedule h) lvl0 u₀.val (canonicalSchedule h).depth + rK))
    (hfr' : s'.frontier = s.frontier) (hwf' : Memory.WellFormed w s')
    (hout' :
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      let subOff := leafSubBitOff tl.leafStageEnv (subtreeBase P lvl0 u₀.val P.depth + rK)
      ∀ off wd, (off + wd ≤ subOff ∨ subOff + leafSubBitsOf P ≤ off) →
        (off + wd ≤ workRadixArrOffOf P ∨
          workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) ≤ off) →
        readBitsAt tl.mm.streamBase off wd w s'.mem = readBitsAt tl.mm.streamBase off wd w s.mem)
    (hoth_it : ∀ i : Fin len,
      i ∉ pass1LeafPlaced g xk
        (subtreeBase (canonicalSchedule h) lvl0 u₀.val (canonicalSchedule h).depth + rK) →
      readItemTuple (canonicalItemBuf h w base) s'.mem i.val =
        readItemTuple (canonicalItemBuf h w base) s.mem i.val)
    (hdoneK : p0 + 1 = leafN (canonicalSchedule h) →
      Pass1LeafDone h w base lvl0 u₀.val rK scheme g xk oldCode highVal s'.mem)
    (hopenK : p0 + 1 < leafN (canonicalSchedule h) →
      let P := canonicalSchedule h
      let LP := pass1LeafPlaced g xk (subtreeBase P lvl0 u₀.val P.depth + rK)
      (∀ i ∈ LP, readItemTuple (canonicalItemBuf h w base) s'.mem i.val =
        pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i) 0
          (oldCode i) (highVal i)) ∧
      (∀ (hcard : LP.card = leafN P) (j : Fin (leafN P)), j.val < p0 + 1 →
        let i := LP.orderEmbOfFin hcard j
        readPairAt (canonicalTreeLayout h w base).mm.streamBase (workRadixArrOffOf P)
          (P.idBits P.depth) (ptrBitsOf P) w s'.mem j.val =
          ((g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i)).val, i.val))) :
    Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
      (k + 1) (subtreeBase (canonicalSchedule h) lvl0 u₀.val (canonicalSchedule h).depth + rK)
      (p0 + 1) extCur s' := by
  let P := canonicalSchedule h
  let b := subtreeBase P lvl0 u₀.val P.depth
  have ro := canonical_region_order h
  have hbc := subtreeBase_add_count_le P hlvl0_d u₀
  have hw_m := (pass1_waitRow_in_region P P.two_le_depth le_rfl hbc).2
  have hlsh_arr := ro.lsh_lt_wth.le.trans hctx.wth_le_arr
  have hm_arr := ro.m_s3.trans (ro.s3_l2.trans (ro.l2_lsh.trans hlsh_arr))
  let uK : Fin (P.numNodes P.depth) := ⟨b + rK, (Nat.add_lt_add_left hrK b).trans_le hbc⟩
  have hsK := (leaf_hdr_bounds (w := w) (base := base) h uK).1
  obtain ⟨-, -, hk_not_ov⟩ := Finset.mem_filter.mp hk_lp
  have hprefK : ((pass1LeafPlaced g xk (b + rK)).filter fun i => i.val < k + 1).card = p0 + 1 := by
    rw [Fin.card_filter_val_lt_succ hk, ite_eq_left hk_lp, hpref]
  have hdisj_lp {r : ℕ} (hne : r ≠ rK) {i : Fin len} (hi : i ∈ pass1LeafPlaced g xk (b + r)) :
      i ∉ pass1LeafPlaced g xk (b + rK) := fun hiK => by
    obtain ⟨-, h1, -⟩ := Finset.mem_filter.mp hi
    obtain ⟨-, h2, -⟩ := Finset.mem_filter.mp hiK
    omega
  refine ⟨hfr'.trans hinv.frontier_eq, hwf', hcur',
    hinv.ext_eq.trans (pass1ExtCount_skip lvl0 P.depth hk hk_not_ov).symm,
    subtreeWaitRow_skip hinv.wait_row hk
      (fun _ _ hm => hk_not_ov (Finset.mem_filter.mp hm).1)
      (fun _ _ _ hhi => hout' _ _ (Or.inl (hhi.trans (hw_m.trans (ro.m_s3.trans hsK))))
        (Or.inl (hhi.trans (hw_m.trans hm_arr)))),
    fun r hr hc => ?_, fun r hr hc => ?_, fun i hi => ?_,
    fun o d hw hs hwk => (hout' o d (hs rK hrK) hwk).trans (hinv.outside_eq o d hw hs hwk)⟩
  · rcases eq_or_ne r rK with rfl | hne
    · exact hdoneK (hprefK.symm.trans hc)
    · rw [leaf_pref_card_skip g xk hk (fun hm => hdisj_lp hne hm hk_lp)] at hc
      let uR : Fin (P.numNodes P.depth) := ⟨b + r, (Nat.add_lt_add_left hr b).trans_le hbc⟩
      obtain ⟨-, hsR_hi, -⟩ := leaf_hdr_bounds (w := w) (base := base) h uR
      exact (hinv.leaf_done r hr hc).congr
        (hout' _ _ (leafSub_disj h (u₁ := uR) (u₂ := uK)
            (fun he => hne (Nat.add_left_cancel he)))
          (Or.inl (hsR_hi.trans hlsh_arr)))
        (fun i hi => hoth_it i (hdisj_lp hne hi))
  · rcases eq_or_ne r rK with rfl | hne
    · obtain ⟨hit, hpr⟩ := hopenK (lt_of_eq_of_lt hprefK.symm hc)
      exact ⟨hit, fun _ hcard j hj => hpr hcard j (hj.trans_eq hprefK)⟩
    · dsimp only at hc ⊢
      rw [leaf_pref_card_skip g xk hk (fun hm => hdisj_lp hne hm hk_lp)] at hc ⊢
      refine ⟨fun i hi => (hoth_it i (hdisj_lp hne hi)).trans ((hinv.leaf_open r hr hc).1 i hi),
        fun hpos => absurd ((leaf_partial_eq_cur hmono (hLP_card r hr) hk hpos hc).symm.trans hnK)
          (by omega)⟩
  · have hne : i.val ≠ k := fun he => hk_not_ov ((Fin.ext he : i = ⟨k, hk⟩) ▸ hi)
    have hnot : i ∉ pass1LeafPlaced g xk (b + rK) := fun hm => by
      obtain ⟨-, -, hn⟩ := Finset.mem_filter.mp hm
      exact hn hi
    rw [hoth_it i hnot, hinv.ov_items i hi]
    exact if_congr (by omega) rfl rfl

private theorem leaf_inv_step_overflow {U V n R p_min q_min p_max q_max len w base lvl0 k
    curU placedU extCur res : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {s₀ s s' : Memory.State}
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (hctx : CanonicalPreForestCtx h w)
    (hmono : Monotone fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val)
    (hLP_card : ∀ r < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth,
      (pass1LeafPlaced g xk (subtreeBase (canonicalSchedule h) lvl0 u₀.val
        (canonicalSchedule h).depth + r)).card = leafN (canonicalSchedule h))
    (hk : k < len) {p0 : ℕ}
    (hinv : Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
      k curU placedU extCur s)
    (hcur' : FiberCursorInv Finset.univ
      (fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val) (k + 1)
      (g.nodeAt (canonicalSchedule h).depth le_rfl (xk ⟨k, hk⟩)).val (p0 + 1))
    (hk_ov : (⟨k, hk⟩ : Fin len) ∈ canonUnplacedDown (canonicalSchedule h) g xk 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth))
    (hp : Pass1OverflowRowPost h w base lvl0 u₀.val (canonicalSchedule h).depth k
      (canonicalSchedule h).two_le_depth le_rfl hk g xk
      (canonUnplacedDown (canonicalSchedule h) g xk 1
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)) s res s') :
    Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
      (k + 1) (g.nodeAt (canonicalSchedule h).depth le_rfl (xk ⟨k, hk⟩)).val (p0 + 1) res s' := by
  let P := canonicalSchedule h
  let b := subtreeBase P lvl0 u₀.val P.depth
  have ro := canonical_region_order h
  have hbc := subtreeBase_add_count_le P hlvl0_d u₀
  have hw_m := (pass1_waitRow_in_region P P.two_le_depth le_rfl hbc).2
  have hlsh_it := ro.lsh_lt_wth.le.trans (hctx.wth_le_arr.trans hctx.arr_le_items)
  have hne_lp {u : ℕ} {i : Fin len} (hi : i ∈ pass1LeafPlaced g xk u) : i.val ≠ k := fun he => by
    obtain ⟨-, -, hn⟩ := Finset.mem_filter.mp hi
    exact hn ((Fin.ext he : i = ⟨k, hk⟩).symm ▸ hk_ov)
  refine ⟨hp.frontier_eq.trans hinv.frontier_eq, hp.wf, hcur', hp.result_eq, hp.wait_row,
    fun r hr hc => ?_, fun r hr hc => ?_, fun i hi => ?_,
    fun o d hw hs hwk => (hp.outside_eq o d hw (hwk.imp (·.trans hctx.arr_le_items) id)).trans
      (hinv.outside_eq o d hw hs hwk)⟩
  · rw [leaf_pref_card_skip g xk hk (fun hm => hne_lp hm rfl)] at hc
    obtain ⟨hs_lo, hs_hi, -⟩ := leaf_hdr_bounds (w := w) (base := base) h
      ⟨b + r, (Nat.add_lt_add_left hr b).trans_le hbc⟩
    exact (hinv.leaf_done r hr hc).congr
      (hp.outside_eq _ _ (Or.inr (hw_m.trans (ro.m_s3.trans hs_lo)))
        (Or.inl (hs_hi.trans hlsh_it)))
      (fun i hi => hp.other_eq i.val (hne_lp hi))
  · dsimp only at hc ⊢
    rw [leaf_pref_card_skip g xk hk (fun hm => hne_lp hm rfl)] at hc ⊢
    refine ⟨fun i hi => (hp.other_eq i.val (hne_lp hi)).trans ((hinv.leaf_open r hr hc).1 i hi),
      fun hpos => ?_⟩
    have heq := leaf_partial_eq_cur hmono (hLP_card r hr) hk hpos hc
    have hge := (mem_leaf_unplaced_iff g xk ⟨k, hk⟩).mp hk_ov
    have hfull : pass1LeafPlaced g xk (b + r) ⊆
        (pass1LeafPlaced g xk (b + r)).filter fun i => i.val < k := fun i hi => by
      obtain ⟨-, hni, hnot⟩ := Finset.mem_filter.mp hi
      have hlt_i := Nat.lt_of_not_ge (mt (mem_leaf_unplaced_iff g xk i).mpr hnot)
      rw [hni, ← heq] at hlt_i
      exact Finset.mem_filter.mpr ⟨hi, Nat.lt_of_not_ge fun hki =>
        Nat.not_lt_of_ge (hge.trans (Finset.orderedRank_mono _ (Fin.le_def.mpr hki))) hlt_i⟩
    exact absurd ((hLP_card r hr).symm.trans_le (Finset.card_le_card hfull)) (Nat.not_le_of_lt hc)
  · rcases eq_or_ne i.val k with he | hne
    · obtain rfl : i = ⟨k, hk⟩ := Fin.ext he
      have ht₀ := hinv.ov_items ⟨k, hk⟩ hk_ov
      dsimp only at ht₀ ⊢
      rw [ite_eq_right (Nat.lt_irrefl k)] at ht₀
      rw [ite_eq_left (Nat.lt_succ_self k), hp.item_eq, ht₀]
      rfl
    · rw [hp.other_eq i.val hne, hinv.ov_items i hi]
      exact if_congr (by omega) rfl rfl

private theorem leaf_collect_branch {U V n R p_min q_min p_max q_max len w base lvl0 k
    curU placedU extCur rK p0 : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {s₀ s : Memory.State}
    (hU : U ≤ 2 ^ w) (hctx : CanonicalPreForestCtx h w)
    (hfr_f : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (htab : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme s.mem)
    (hch : ChooseTabRep (canonicalTreeLayout h w base).mm (canonicalTreeLayout h w base).mmRep
      (chooseTabOffOf (canonicalSchedule h)) s.mem)
    (hlvl0_1 : 1 ≤ lvl0) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hmono : Monotone fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val)
    (hLP_card : ∀ r < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth,
      (pass1LeafPlaced g xk (subtreeBase (canonicalSchedule h) lvl0 u₀.val
        (canonicalSchedule h).depth + r)).card = leafN (canonicalSchedule h))
    (hid_inj : Set.InjOn
      (fun i : Fin len => (g.idAt (canonicalSchedule h).depth
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl (xk i) :
        Fin (leafU (canonicalSchedule h))))
      (pass1LeafPlaced g xk
        (subtreeBase (canonicalSchedule h) lvl0 u₀.val (canonicalSchedule h).depth + rK)))
    (hk : k < len)
    (hinv : Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
      k curU placedU extCur s)
    (hrK : rK < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth)
    (hnK : (g.nodeAt (canonicalSchedule h).depth le_rfl (xk ⟨k, hk⟩)).val =
      subtreeBase (canonicalSchedule h) lvl0 u₀.val (canonicalSchedule h).depth + rK)
    (hp0_eq : p0 = (Finset.univ.filter fun i =>
      (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val =
        (g.nodeAt (canonicalSchedule h).depth le_rfl (xk ⟨k, hk⟩)).val).orderedRank ⟨k, hk⟩)
    (hp0_lt : p0 < leafN (canonicalSchedule h))
    (hcur' : FiberCursorInv Finset.univ
      (fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val) (k + 1)
      (subtreeBase (canonicalSchedule h) lvl0 u₀.val (canonicalSchedule h).depth + rK) (p0 + 1)) :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 u₀.val P.depth
    let idVal := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk ⟨k, hk⟩)).val
    let arg : Pass1LeafCollectArgs :=
      ⟨canonicalLeafGroupEnv h w base lvl0 u₀.val, rK, p0, idVal, k⟩
    readItemTuple (canonicalItemBuf h w base) s.mem k =
      pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk ⟨k, hk⟩) 0
        (oldCode ⟨k, hk⟩) (highVal ⟨k, hk⟩) ∧
    Pass1LeafCollectPre w arg s ∧
    Memory.FramedTriple w s (pass1LeafCollectProg arg)
      (12 + if p0 + 1 = leafN P then 278 * P.nFloor P.depth else 0) (pass1PreMod h w base)
      (fun _ s' => Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
        (k + 1) (b + rK) (p0 + 1) extCur s') := by
  intro P b _ arg
  let idOf : Fin len → Fin (leafU P) :=
    fun i => g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i)
  have hrk_lt := lt_of_eq_of_lt hp0_eq.symm hp0_lt
  have hk_lp : (⟨k, hk⟩ : Fin len) ∈ pass1LeafPlaced g xk (b + rK) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnK,
      mt (mem_leaf_unplaced_iff g xk ⟨k, hk⟩).mp (Nat.not_le_of_lt hrk_lt)⟩
  obtain ⟨hpref, hrk_lp⟩ := leaf_pref_card_of_lt g xk hk hrk_lt
  rw [← hp0_eq, hnK] at hpref hrk_lp
  obtain ⟨hopen_it, hopen_pr⟩ := hinv.leaf_open rK hrK (lt_of_eq_of_lt hpref hp0_lt)
  have hcardK := hLP_card rK hrK
  have hemb : (pass1LeafPlaced g xk (b + rK)).orderEmbOfFin hcardK ⟨p0, hp0_lt⟩ = ⟨k, hk⟩ := by
    refine Eq.trans ?_ (orderEmbOfFin_orderedRank hcardK hk_lp (lt_of_eq_of_lt hrk_lp hp0_lt))
    exact congrArg (fun j => (pass1LeafPlaced g xk (b + rK)).orderEmbOfFin hcardK j)
      (Fin.ext hrk_lp.symm)
  refine ⟨hopen_it ⟨k, hk⟩ hk_lp, ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hp0_lt) with hacc | hfin
  · obtain ⟨hpre, hft⟩ := pass1LeafCollect_accum_spec (lvl0 := lvl0) (subRoot := u₀.val)
      (rLeaf := rK) hU hfr_f hinv.wf hacc (idOf ⟨k, hk⟩).isLt
      ((hk.trans_le hlen).trans (canonical_workMax_lt_two_pow_ptrBits h))
    refine ⟨hpre, (hft.frame_mono Set.subset_union_right).mono (by omega) fun _ s' hp => ?_⟩
    have hit (i : Fin len) : readItemTuple (canonicalItemBuf h w base) s'.mem i.val =
        readItemTuple (canonicalItemBuf h w base) s.mem i.val :=
      readItemTuple_congr fun _ _ hlo _ =>
        hp.outside_eq _ _ (Or.inr ((Nat.le_add_right _ _).trans hlo))
    exact leaf_inv_step_collect u₀ hlvl0_d hctx hmono hLP_card hk hinv hrK hnK hcur' hpref hk_lp
      hp.frontier_eq hp.wf
      (fun o d _ hwk => hp.outside_eq o d (hwk.imp id (Nat.le_add_right _ _).trans))
      (fun i _ => hit i) (fun he => absurd he hacc.ne) fun _ =>
        ⟨fun i hi => (hit i).trans (hopen_it i hi), fun _ j hj => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
          · exact (hp.pair_other j.val hjlt.ne).trans
              (hopen_pr ((Nat.zero_lt_of_lt hjlt).trans_eq hpref.symm) hcardK j
                (hjlt.trans_eq hpref.symm))
          · dsimp only
            rw [show j = ⟨p0, hp0_lt⟩ from Fin.ext hjeq, hemb]
            exact hp.pair_eq⟩
  · obtain ⟨hpre, hft⟩ := pass1LeafCollect_finish_spec (idOf := idOf) hU hfr_f hinv.wf htab hch
      hlvl0_1 hlvl0_d u₀.isLt hlen hrK hcardK hid_inj hfin fun j hj =>
        hopen_pr ((Nat.zero_lt_of_lt hj).trans_eq hpref.symm) hcardK j (hj.trans_eq hpref.symm)
    dsimp only [b, P] at hemb hpre hft
    rw [hemb] at hpre hft
    refine ⟨hpre, (hft.frame_mono Set.subset_union_right).mono (by
      rw [ite_eq_left hfin]
      exact (Nat.add_comm _ _).le) fun _ s' hp => ?_⟩
    exact leaf_inv_step_collect u₀ hlvl0_d hctx hmono hLP_card hk hinv hrK hnK hcur' hpref hk_lp
      hp.frontier_eq hp.wf hp.outside_eq hp.unplaced_eq
      (fun _ => ⟨hp.card_eq, hp.subIdx_eq, fun i hi => by
        rw [hp.placed_eq i hi, hopen_it i hi]
        rfl⟩)
      (fun hlt => by omega)

private theorem leaf_overflow_branch {U V n R p_min q_min p_max q_max len w base lvl0 k
    curU placedU extCur p0 : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {s₀ s : Memory.State}
    (hU : U ≤ 2 ^ w) (hctx : CanonicalPreForestCtx h w)
    (hfr_s : base + totalSpaceWords h w ≤ s.frontier)
    (hsd : SeedsAndDescReady h w base g s.mem)
    (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hload : SubtreeLoadReady (canonicalSchedule h) g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hmono : Monotone fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val)
    (hrng : ∀ i : Fin len,
      let P := canonicalSchedule h
      let b := subtreeBase P lvl0 u₀.val P.depth
      b ≤ (g.nodeAt P.depth le_rfl (xk i)).val ∧
        (g.nodeAt P.depth le_rfl (xk i)).val < b + subtreeCount P lvl0 P.depth)
    (hk : k < len)
    (hinv : Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
      k curU placedU extCur s)
    (hcur' : FiberCursorInv Finset.univ
      (fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val) (k + 1)
      (g.nodeAt (canonicalSchedule h).depth le_rfl (xk ⟨k, hk⟩)).val (p0 + 1))
    (hrk_ge : leafN (canonicalSchedule h) ≤ (Finset.univ.filter fun i =>
      (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val =
        (g.nodeAt (canonicalSchedule h).depth le_rfl (xk ⟨k, hk⟩)).val).orderedRank ⟨k, hk⟩) :
    let P := canonicalSchedule h
    let buf := canonicalItemBuf h w base
    let arg : Pass1OverflowArgs :=
      ⟨stepWaitCtxOf (canonicalTreeLayout h w base), buf, P.idBits lvl0 / 4, lvl0, P.depth,
        extCur, k, readItemTuple buf s.mem k⟩
    (readItemTuple buf s.mem k).f3 = (g.nodeAt P.depth le_rfl (xk ⟨k, hk⟩)).val ∧
    Pass1InnerOverflowPre w arg s ∧
    Memory.FramedTriple w s (pass1InnerOverflowProg arg)
      (282 + pass1EdgeCost P P.depth) (pass1PreMod h w base)
      (fun res s' => Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
        (k + 1) (g.nodeAt P.depth le_rfl (xk ⟨k, hk⟩)).val (p0 + 1) res s') := by
  intro P buf arg
  have hk_ov := (mem_leaf_unplaced_iff g xk ⟨k, hk⟩).mpr hrk_ge
  have ht₀ : readItemTuple buf s.mem k =
      pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk ⟨k, hk⟩) 0
        (oldCode ⟨k, hk⟩) (highVal ⟨k, hk⟩) :=
    (hinv.ov_items ⟨k, hk⟩ hk_ov).trans (ite_eq_right (Nat.lt_irrefl k))
  have hrK := Nat.sub_lt_left_of_lt_add (hrng ⟨k, hk⟩).1 (hrng ⟨k, hk⟩).2
  obtain ⟨ho_pre, ho_ft⟩ := pass1InnerOverflow_row_spec (subRoot := u₀.val) hU hfr_s hinv.wf
    hsd P.two_le_depth le_rfl hlvl0_d hlen hk (fun i _ => hrng i) hk_ov
    (fun i₁ h₁ i₂ h₂ hid => hload.fiber_id_inj hxk_inj hxk_img hlvl0_d P.two_le_depth le_rfl
      (Fin.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)) hid)
    (leaf_fiber_stats hload hxk_inj hxk_img hrK).2 hinv.wait_row
    ⟨congrArg ItemTuple.f0 ht₀, congrArg ItemTuple.f2 ht₀, congrArg ItemTuple.f3 ht₀⟩
  dsimp only [arg]
  rw [hinv.ext_eq]
  exact ⟨congrArg ItemTuple.f3 ht₀, ho_pre, ho_ft.mono le_rfl fun _ _ hp =>
    leaf_inv_step_overflow u₀ hlvl0_d hctx hmono
      (fun r hr => (leaf_fiber_stats hload hxk_inj hxk_img hr).1) hk hinv hcur' hk_ov hp⟩

private theorem leaf_scan_step_pre {w k curU placedU extCur uVal : ℕ}
    {env : Pass1LeafScanEnv} {s : Memory.State} {it : ItemTuple}
    (hrd_pre : ReadItemTuplePre w (env.buf, k) s)
    (hrd_res : (Memory.spec 0).clientResult s (readItemTupleGenProg (env.buf, k)) = it)
    (hrd_st : (Memory.spec 0).clientState s (readItemTupleGenProg (env.buf, k)) = s)
    (hf3 : it.f3 = uVal) (hk1 : Fits w (k + 1))
    (hp1 : Fits w ((if uVal = curU then placedU else 0) + 1))
    (h1 : (if uVal = curU then placedU else 0) < env.lg.ls.mm.nLeaf →
      env.lg.baseU ≤ uVal ∧ Pass1LeafCollectPre w
        ⟨env.lg, uVal - env.lg.baseU, if uVal = curU then placedU else 0, it.f0, k⟩ s)
    (h2 : ¬ (if uVal = curU then placedU else 0) < env.lg.ls.mm.nLeaf →
      Pass1InnerOverflowPre w ⟨env.sw, env.buf, env.lg.qB, env.lvl0, env.sw.depth, extCur, k, it⟩
        s) :
    Pass1LeafScanStepPre w (env, ((k, curU), (placedU, extCur))) s := by
  dsimp only [Pass1LeafScanStepPre]
  rw [hrd_res, hrd_st, resetCursorProg_eq_pure, StateTransitionSpec.clientResult_pure,
    StateTransitionSpec.clientState_pure, hf3]
  exact ⟨hrd_pre, hk1, hp1, h1, h2⟩

private theorem leaf_scan_step {U V n R p_min q_min p_max q_max w base lvl0 len k
    curU placedU extCur : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {s₀ s : Memory.State}
    (hU : U ≤ 2 ^ w) (hctx : CanonicalPreForestCtx h w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hsd₀ : SeedsAndDescReady h w base g s₀.mem)
    (htab₀ : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme s₀.mem)
    (hch₀ : ChooseTabRep (canonicalTreeLayout h w base).mm (canonicalTreeLayout h w base).mmRep
      (chooseTabOffOf (canonicalSchedule h)) s₀.mem)
    (hlvl0_1 : 1 ≤ lvl0) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hload : SubtreeLoadReady (canonicalSchedule h) g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hxk_mono : Monotone fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h)) (hlen_fit : len < 2 ^ w)
    (hdesc_alt : descBaseOffOf (canonicalSchedule h) ≤ altSeedRegionOffOf (canonicalSchedule h))
    (hrng : ∀ i : Fin len,
      let P := canonicalSchedule h
      let b := subtreeBase P lvl0 u₀.val P.depth
      b ≤ (g.nodeAt P.depth le_rfl (xk i)).val ∧
        (g.nodeAt P.depth le_rfl (xk i)).val < b + subtreeCount P lvl0 P.depth)
    (hk : k < len)
    (hinv : Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
      k curU placedU extCur s)
    (hmod : Memory.Modifies (pass1PreMod h w base) s₀ s) :
    let P := canonicalSchedule h
    let fLeaf : Fin len → ℕ := fun i => (g.nodeAt P.depth le_rfl (xk i)).val
    let trig := (Finset.univ.filter fun i : Fin len =>
      (Finset.univ.filter fun j => fLeaf j = fLeaf i).orderedRank i + 1 = leafN P).image Fin.val
    let env : Pass1LeafScanEnv :=
      ⟨canonicalLeafGroupEnv h w base lvl0 u₀.val, stepWaitCtxOf (canonicalTreeLayout h w base),
        canonicalItemBuf h w base, lvl0⟩
    Pass1LeafScanStepPre w (env, ((k, curU), (placedU, extCur))) s ∧
    Memory.FramedTriple w s (pass1LeafScanStepProg (env, ((k, curU), (placedU, extCur))))
      ((294 + pass1EdgeCost P P.depth) + if k ∈ trig then 278 * P.nFloor P.depth else 0)
      (pass1PreMod h w base)
      (Pass1LeafInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ (k + 1)) := by
  intro P fLeaf trig env
  let b := subtreeBase P lvl0 u₀.val P.depth
  have hfr_s := hfr.trans_eq hinv.frontier_eq.symm
  have hfr_f := canonical_forest_frontier hfr_s
  have hlow := leaf_outside_below_alt hctx hlvl0_d u₀ hinv.outside_eq
  obtain ⟨hrd_pre, -, hrd_res, hrd_st, hrd_ft⟩ := pass1_readItem_step
    (buf := canonicalItemBuf h w base)
    (hctx.itemBuf_valid hfr_f ((Nat.succ_le_of_lt hk).trans hlen))
  obtain ⟨hp0_eq, hp0_le, hcur'⟩ :=
    fiberCursorInv_step (hxk_mono.monotoneOn _) hk (Finset.mem_univ _) hinv.cursor
  let p0 := if fLeaf ⟨k, hk⟩ = curU then placedU else 0
  have hk1 : Fits w (k + 1) := lt_of_le_of_lt (Nat.succ_le_of_lt hk) hlen_fit
  have hp1 : Fits w (p0 + 1) := lt_of_le_of_lt (Nat.succ_le_succ hp0_le) hk1
  by_cases hp0_lt : p0 < leafN P
  · have hnK : fLeaf ⟨k, hk⟩ = b + (fLeaf ⟨k, hk⟩ - b) := (Nat.add_sub_of_le (hrng ⟨k, hk⟩).1).symm
    obtain ⟨htab, hch⟩ := pass1_tables_congr htab₀ hch₀ fun _ _ hh => hlow _ _ (hh.trans hdesc_alt)
    obtain ⟨ht₀, hc_pre, hc_ft⟩ := leaf_collect_branch hU hctx hfr_f htab hch hlvl0_1 hlvl0_d
      u₀ hlen hxk_mono (fun r hr => (leaf_fiber_stats hload hxk_inj hxk_img hr).1)
      (fun i₁ h₁ i₂ h₂ hid => by
        obtain ⟨-, hn₁, -⟩ := Finset.mem_filter.mp h₁
        obtain ⟨-, hn₂, -⟩ := Finset.mem_filter.mp h₂
        exact hload.fiber_id_inj hxk_inj hxk_img hlvl0_d P.two_le_depth le_rfl
          (Fin.ext (hn₁.trans hn₂.symm)) hid)
      hk hinv (Nat.sub_lt_left_of_lt_add (hrng ⟨k, hk⟩).1 (hrng ⟨k, hk⟩).2) hnK hp0_eq hp0_lt
      (Eq.subst (motive := fun u => FiberCursorInv Finset.univ fLeaf (k + 1) u (p0 + 1)) hnK hcur')
    have hcost : 12 + (0 + (12 + if p0 + 1 = leafN P then 278 * P.nFloor P.depth else 0)) ≤
        (294 + pass1EdgeCost P P.depth) + if k ∈ trig then 278 * P.nFloor P.depth else 0 := by
      by_cases hf : p0 + 1 = leafN P
      · have hkt : k ∈ trig := Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (congrArg (· + 1) hp0_eq.symm).trans hf⟩, rfl⟩
        rw [ite_eq_left hf, ite_eq_left hkt]
        omega
      · rw [ite_eq_right hf]
        omega
    refine ⟨leaf_scan_step_pre hrd_pre (hrd_res.trans ht₀) hrd_st rfl hk1 hp1
      (fun _ => ⟨(hrng ⟨k, hk⟩).1, hc_pre⟩) (fun hn => absurd hp0_lt hn), ?_⟩
    dsimp only [pass1LeafScanStepProg]
    refine Memory.FramedTriple.mono (hrd_ft.call_eq (Set.empty_subset _) ?_) hcost (fun _ _ => id)
    rw [ht₀]
    refine (resetCursor_framedTriple _ _ _ s).call_eq (Set.empty_subset _)
      (Memory.FramedTriple.ite (fun _ => hc_ft.call (c₂ := 0) subset_rfl fun _ s' hinv' _ =>
        Memory.FramedTriple.pure ⟨rfl, Eq.subst (motive := fun u =>
          Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
            (k + 1) u (p0 + 1) extCur s') hnK.symm hinv'⟩) (fun hn => absurd hp0_lt hn))
  · have hsd := ready_of_scratch_stream_mod hsd₀
      ((Nat.le_add_right _ _).trans (canonical_forest_frontier hfr)) hmod hlow
    obtain ⟨hf3, ho_pre, ho_ft⟩ := leaf_overflow_branch hU hctx hfr_s hsd hlvl0_d u₀ hload
      hxk_inj hxk_img hlen hxk_mono hrng hk hinv hcur' ((Nat.le_of_not_lt hp0_lt).trans_eq hp0_eq)
    refine ⟨leaf_scan_step_pre hrd_pre hrd_res hrd_st hf3 hk1 hp1
      (fun hc => absurd hc hp0_lt) (fun _ => ho_pre), ?_⟩
    dsimp only [pass1LeafScanStepProg]
    refine Memory.FramedTriple.mono ?_
      (show 12 + (0 + (282 + pass1EdgeCost P P.depth)) ≤ _ by omega) (fun _ _ => id)
    refine hrd_ft.call_eq (Set.empty_subset _)
      ((resetCursor_framedTriple _ _ _ s).call_eq (Set.empty_subset _) ?_)
    rw [hf3]
    exact Memory.FramedTriple.ite (fun hc => absurd hc hp0_lt) fun _ =>
      ho_ft.call (c₂ := 0) subset_rfl fun _ _ hinv' _ => Memory.FramedTriple.pure ⟨rfl, hinv'⟩

/-- Amortized pre-forest `Memory.FramedTriple` and `Pass1LeafScanPre` for `pass1LeafScanLoopProg`
under `U ≤ 2 ^ w` (no `V ≤ 2 ^ w` or `TreeMemRep`). -/
theorem pass1LeafScan_spec {U V n R p_min q_min p_max q_max w base lvl0 len : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hsd₀ : SeedsAndDescReady h w base g s₀.mem)
    (htab₀ : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme s₀.mem)
    (hch₀ : ChooseTabRep (canonicalTreeLayout h w base).mm (canonicalTreeLayout h w base).mmRep
      (chooseTabOffOf (canonicalSchedule h)) s₀.mem)
    (hlvl0_1 : 1 ≤ lvl0) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hload : SubtreeLoadReady (canonicalSchedule h) g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hxk_mono : Monotone fun k => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk k)).val)
    (hrow₀ :
      let P := canonicalSchedule h
      let b := subtreeBase P lvl0 u₀.val P.depth
      let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
      SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase P.depth b
        (subtreeCount P lvl0 P.depth) P.two_le_depth le_rfl
        (fun r => U₁.filter fun i => (g.nodeAt P.depth le_rfl (xk i)).val = b + r) 0 s₀.mem)
    (hbuf₀ : ∀ k : Fin len,
      readItemTuple (canonicalItemBuf h w base) s₀.mem k.val =
        pass1CoordTuple g (canonicalSchedule h).depth
          (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl (xk k) 0
          (oldCode k) (highVal k)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let env : Pass1LeafScanEnv :=
      ⟨canonicalLeafGroupEnv h w base lvl0 u₀.val, stepWaitCtxOf tl,
        canonicalItemBuf h w base, lvl0⟩
    Pass1LeafScanPre w (env, len) s₀ ∧
    Memory.FramedTriple w s₀ (pass1LeafScanLoopProg (env, len))
      ((294 + pass1EdgeCost P P.depth) * len +
        278 * (subtreeCount P lvl0 P.depth * P.nFloor P.depth))
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (fun _ s' => Pass1LeafScanPost h w base lvl0 u₀ scheme g xk oldCode highVal s₀ s') := by
  intro P tl env
  let b := subtreeBase P lvl0 u₀.val P.depth
  let fLeaf : Fin len → ℕ := fun i => (g.nodeAt P.depth le_rfl (xk i)).val
  let trig := (Finset.univ.filter fun i : Fin len =>
    (Finset.univ.filter fun j => fLeaf j = fLeaf i).orderedRank i + 1 = leafN P).image Fin.val
  have hctx := canonical_preForest_ctx h hU
  have hlen : len ≤ workMaxSubtreeItems P :=
    (hload.len_le_nHigh hxk_inj hxk_img hlvl0_1).trans (nHigh_le_workMax P hlvl0_1 hlvl0_d)
  have hlen_fit : len < 2 ^ w := (hlen.trans_lt (canonical_workMax_lt_two_pow_ptrBits h)).trans_le
    (Nat.pow_le_pow_right Nat.two_pos (canonical_ptrBits_bounds h hU).2)
  have hsb₀ := (Nat.le_add_right _ _).trans (canonical_forest_frontier hfr)
  obtain ⟨hds, hsa, -, -⟩ := seedRegion_le_waitRegion P
  have hdesc_alt : descBaseOffOf P ≤ altSeedRegionOffOf P :=
    ((Nat.le_add_right _ _).trans hds).trans hsa
  have hrng (i : Fin len) : b ≤ fLeaf i ∧ fLeaf i < b + subtreeCount P lvl0 P.depth := by
    obtain ⟨-, -, hin⟩ := xk_nodeAt_inSubtree hxk_img hlvl0_d le_rfl i
    exact ((inSubtree_iff_range P u₀ _).mp hin).2
  have hstats := fun r hr => leaf_fiber_stats (r := r) hload hxk_inj hxk_img hr
  have hinv₀ : Pass1LeafInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ 0
      ((0, 0), (0, 0)) s₀ :=
    ⟨rfl, rfl, hwf₀, fiberCursorInv_zero _ _, (pass1ExtCount_zero _ _ _).symm, hrow₀,
      fun _ _ hc => by
        rw [Finset.filter_eq_empty_iff.mpr fun _ _ => Nat.not_lt_zero _, Finset.card_empty] at hc
        exact absurd ((P.nLow_pos le_rfl).trans_eq hc.symm) (Nat.not_succ_le_zero 0),
      fun _ _ _ => ⟨fun i _ => hbuf₀ i, fun hp => by
        rw [Finset.filter_eq_empty_iff.mpr fun _ _ => Nat.not_lt_zero _, Finset.card_empty] at hp
        exact absurd hp (Nat.lt_irrefl 0)⟩,
      fun i _ => (hbuf₀ i).trans (ite_eq_right (Nat.not_lt_zero _)).symm,
      fun _ _ _ _ _ => rfl⟩
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate_sum (w := w) (s := s₀) (d := env)
    (n := len) (a₀ := ((0, 0), (0, 0))) (S := pass1PreMod h w base)
    (body := pass1LeafScanStepProg) (safe := Pass1LeafScanStepPre)
    (Q := fun _ s' => Pass1LeafScanPost h w base lvl0 u₀ scheme g xk oldCode highVal s₀ s')
    (fun k => (294 + pass1EdgeCost P P.depth) + if k ∈ trig then 278 * P.nFloor P.depth else 0)
    (Pass1LeafInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀) hinv₀
    (fun k hk ⟨⟨k', curU⟩, ⟨placedU, extCur⟩⟩ s ⟨hk_eq, hinv⟩ hmod => by
      subst hk_eq
      exact leaf_scan_step hU hctx hfr hsd₀ htab₀ hch₀ hlvl0_1 hlvl0_d u₀ hload hxk_inj hxk_img
        hxk_mono hlen hlen_fit hdesc_alt hrng hk hinv hmod)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ s' ⟨_, hinv⟩ hmod =>
      ⟨hinv.frontier_eq, hinv.wf,
        ready_of_scratch_stream_mod hsd₀ hsb₀ hmod
          (leaf_outside_below_alt hctx hlvl0_d u₀ hinv.outside_eq),
        fun r hr => hinv.leaf_done r hr
          ((congrArg Finset.card (Finset.filter_true_of_mem fun i _ => i.isLt)).trans
            (hstats r hr).1),
        hinv.wait_row, fun i hi => (hinv.ov_items i hi).trans (ite_eq_left i.isLt),
        hinv.outside_eq⟩)
  refine ⟨hsafe, ?_⟩
  dsimp only [pass1LeafScanLoopProg, pass1LeafScanRawProg]
  refine Memory.FramedTriple.mono ?_ (leaf_cost_sum_le (nL := leafN P) fLeaf hrng) (fun _ _ => id)
  exact hloop.call (c₂ := 0) subset_rfl fun _ _ hp _ => Memory.FramedTriple.pure (a := ()) hp

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
