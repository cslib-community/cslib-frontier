/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

/-!
# Bitstream Waiting-List Extraction and Canonical Rebuild `WaitEntries`

Word-RAM bitstream waiting-list extraction and canonical leaf-order rebuild transitions toward
`#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5), building directly on the pure
scheme-independent waiting-list tracking API (`WaitEntries`, `waitEntriesOf`,
`leafDomOfWaitEntries`, `storeLvlOfWaitEntries`, `stepWaitNormalInsert`, `stepWaitDeleteAt`, and
normal-path / prefix-delete transitions) in
`CslibFrontier/DataStructure/Dictionary/SubconstantRedundancy/BridgeMath.lean`:

1. **Bitstream waiting-list extraction (`extractWaitList`, `extractWaitEntries`)**: reads raw
   `(id_cur, id_prev)` entry lists directly from the packed bitstream (`WaitingListRep`), proves
   slice congruence (`extractWaitList_congr`), and proves representation recovery
   (`extractWaitList_of_rep`, `extractWaitEntries_of_treeMemRep`).
2. **Canonical leaf ordering and rebuild `WaitEntries` (`canonLeafKey`, `canonLeafSortedList`,
   `canonIdxRank`, `canonUnplacedDown`, `rawWaitFromSorted`, `canonSubtreeWaitEntries`,
   `canonFullWait`, `canonDrainedExtLvl`, `stepWaitSubtreeRehash`)**: orders leaf-routed active
   keys lexicographically by `(nodeAt depth, idAt depth)`, proves uniqueness of strictly
   leaf-key-sorted listings (`list_ofFn_eq_canonLeafSortedList`), rank and bottom-up overflow
   monotonicity (`canonIdxRank_lt_card`, `canonIdxRank_lt_of_lt`, `canonUnplacedDown_antitone`),
   list-invariance of bottom-up waiting-list placement (`rawWaitFromSorted_eq_of_list_eq`,
   `canonSubtreeWaitEntries_eq_rawWaitFromSorted`), full-tree and drained-level recovery
   (`canonFullWait_eq_canonSubtreeWaitEntries`, `canonDrainedExtLvl_of_getElem?`), and
   in-subtree / outside-subtree transition equations for `stepWaitSubtreeRehash`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.extractWaitList`,
  `extractWaitEntries`, `waitListRaw`: bitstream waiting-list extractors and raw list projection.
* `canonLeafKey`, `canonLeafSortedList`: lexicographic leaf ordering key and canonical sorted item
  list.
* `canonIdxRank`, `canonUnplacedDown`, `rawWaitFromSorted`: canonical bottom-up overflow placement
  and per-node waiting-list recovery.
* `canonSubtreeWaitEntries`, `canonFullWait`, `canonDrainedExtLvl`, `stepWaitSubtreeRehash`:
  scheme-independent waiting-list snapshots for full-tree and localized subtree rebuilds.

## Main results

* `extractWaitList_congr`, `extractWaitList_of_rep`, `extractWaitEntries_of_treeMemRep`: bitstream
  congruence and exact `WaitingListRep` / `TreeMemRep` recovery into `waitEntriesOf`.
* `canonLeafKey_le_iff`, `canonLeafKey_injOn`, `list_ofFn_eq_canonLeafSortedList`: lexicographic
  comparison, injectivity, and uniqueness of canonical leaf-sorted listings.
* `canonIdxRank_lt_card`, `canonIdxRank_lt_of_lt`, `canonUnplacedDown_antitone`: fiber-rank bounds
  and monotonicity of bottom-up overflow sets.
* `rawWaitFromSorted_eq_of_list_eq`, `canonSubtreeWaitEntries_eq_rawWaitFromSorted`,
  `canonFullWait_eq_canonSubtreeWaitEntries`, `canonDrainedExtLvl_of_getElem?`,
  `stepWaitSubtreeRehash_inSubtree`, `stepWaitSubtreeRehash_outside`: list-extensionality,
  canonical snapshot restriction, drained external-level recovery, and localized rehash frame laws.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

/-! ## Section 1: Bitstream `WaitEntries` Extraction -/

/-- Extract the raw `(id_cur, id_prev)` entry list of a waiting list represented at `e` in `mem`. -/
@[expose] def extractWaitList (e : WaitListEnv) (mem : ℕ → ℕ) : List (ℕ × ℕ) :=
  let cnt := readBitsAt e.streamBase e.waitBitOff e.cntBits e.w mem
  let keys := readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w mem
  let vals := readBitsAt e.streamBase (waitValsOff e) (e.cap * e.idPrevBits) e.w mem
  (List.range cnt).map fun j =>
    (laneGet (e.idCurBits + 4) keys j - 1, laneGet e.idPrevBits vals j)

/-- Extract raw waiting-list entry lists for all tree levels `2 ≤ ℓ ≤ P.depth` and nodes
`u < P.numNodes ℓ` from `mem` (returning `[]` out of range). -/
@[expose] def extractWaitEntries (P : TreeSchedule) (w streamBase : ℕ) (mem : ℕ → ℕ) :
    WaitEntries := fun ℓ u =>
  if 2 ≤ ℓ ∧ ℓ ≤ P.depth ∧ u < P.numNodes ℓ then
    extractWaitList (nodeWaitEnv P w streamBase ℓ u) mem
  else []

/-- Convert a pure `WaitingList` to a non-dependent `List (ℕ × ℕ)`. -/
@[expose] def waitListRaw {I_cur I_prev cap : ℕ}
    (wl : WaitingList I_cur I_prev cap) : List (ℕ × ℕ) :=
  wl.entries.map fun p => (p.1.val, p.2.val)

/-- `extractWaitList` depends only on the slice `[e.waitBitOff, e.waitBitOff + waitSliceBits e)`. -/
theorem extractWaitList_congr {e : WaitListEnv} {mem₁ mem₂ : ℕ → ℕ}
    (heq : ∀ off wd, e.waitBitOff ≤ off → off + wd ≤ e.waitBitOff + waitSliceBits e →
      readBitsAt e.streamBase off wd e.w mem₁ = readBitsAt e.streamBase off wd e.w mem₂) :
    extractWaitList e mem₁ = extractWaitList e mem₂ := by
  have hc : e.waitBitOff + e.cntBits ≤ e.waitBitOff + waitSliceBits e :=
    Nat.add_le_add_left ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _
  have hk : waitKeysOff e + e.cap * (e.idCurBits + 4) ≤ e.waitBitOff + waitSliceBits e :=
    (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  have hv1 : e.waitBitOff ≤ waitValsOff e :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hv2 : waitValsOff e + e.cap * e.idPrevBits ≤ e.waitBitOff + waitSliceBits e := by
    dsimp only [waitValsOff, waitSliceBits]
    omega
  dsimp only [extractWaitList]
  rw [heq e.waitBitOff e.cntBits le_rfl hc,
    heq (waitKeysOff e) (e.cap * (e.idCurBits + 4)) (Nat.le_add_right _ _) hk,
    heq (waitValsOff e) (e.cap * e.idPrevBits) hv1 hv2]

/-- `extractWaitList` recovers `waitListRaw wl` whenever `WaitingListRep e wl mem` holds. -/
theorem extractWaitList_of_rep {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {mem : ℕ → ℕ}
    (hrep : WaitingListRep e wl mem) :
    extractWaitList e mem = waitListRaw wl := by
  dsimp only [extractWaitList, waitListRaw]
  rw [hrep.cnt_eq]
  refine List.ext_getElem ?_ fun j hj1 _ => ?_
  · rw [List.length_map, List.length_range, List.length_map]
  · have hj : j < wl.entries.length := by
      rwa [List.length_map, List.length_range] at hj1
    rw [List.getElem_map, List.getElem_range, List.getElem_map,
      hrep.key_lane_eq j hj, hrep.val_lane_eq j hj]
    exact Prod.ext (Nat.add_sub_cancel _ 1) rfl

/-- Under `TreeMemRep`, `extractWaitEntries` equals `waitEntriesOf`. -/
theorem extractWaitEntries_of_treeMemRep {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem : ℕ → ℕ}
    (hrep : TreeMemRep h w base scheme st padCard mem) :
    extractWaitEntries (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase mem =
      waitEntriesOf (canonicalSchedule h) st := by
  funext ℓ u
  dsimp only [extractWaitEntries, waitEntriesOf]
  split_ifs with hc
  · exact extractWaitList_of_rep (hrep.waitRep ℓ hc.1 hc.2.1 ⟨u, hc.2.2⟩)
  · rfl

/-! ## Section 2: Canonical Leaf Ordering and Rebuild `WaitEntries` -/

/-- Lexicographic integer key `(nodeAt depth x, idAt depth x)` ordering leaf-routed items. -/
@[expose] noncomputable def canonLeafKey (P : TreeSchedule) (g : P.SeedAssignment)
    (x : Fin P.paddedUniv) : ℕ :=
  (g.nodeAt P.depth le_rfl x).val * 2 ^ P.idBits P.depth +
    (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val

/-- `canonLeafKey` compares lexicographically on `(nodeAt depth, idAt depth)`. -/
theorem canonLeafKey_le_iff (P : TreeSchedule) (g : P.SeedAssignment)
    (x y : Fin P.paddedUniv) :
    canonLeafKey P g x ≤ canonLeafKey P g y ↔
      (g.nodeAt P.depth le_rfl x).val < (g.nodeAt P.depth le_rfl y).val ∨
        ((g.nodeAt P.depth le_rfl x).val = (g.nodeAt P.depth le_rfl y).val ∧
         (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val ≤
           (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).val) := by
  dsimp only [canonLeafKey]
  have hix := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).isLt
  have hiy := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).isLt
  rcases lt_trichotomy (g.nodeAt P.depth le_rfl x).val (g.nodeAt P.depth le_rfl y).val with
    hlt | heq | hgt
  · have hstep := Nat.mul_le_mul_right (2 ^ P.idBits P.depth) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hstep
    exact ⟨fun _ => Or.inl hlt, fun _ => by omega⟩
  · rw [heq]
    exact ⟨fun h => Or.inr ⟨rfl, by omega⟩, fun h => by rcases h with h | ⟨_, h⟩ <;> omega⟩
  · have hstep := Nat.mul_le_mul_right (2 ^ P.idBits P.depth) (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at hstep
    exact ⟨fun h => by omega, fun h => by rcases h with h | ⟨h, _⟩ <;> omega⟩

/-- Under good leaf-ID injectivity on every leaf under `(lvl0, u₀)`, `canonLeafKey` is injective on
`g.activeAt S lvl0 hlvl0 u₀`. -/
theorem canonLeafKey_injOn {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)}
    (hinj_leaf : ∀ u : Fin (P.numNodes P.depth), P.InSubtree lvl0 u₀ P.depth u →
      Set.InjOn (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl)
        (g.activeAt S P.depth le_rfl u)) :
    Set.InjOn (canonLeafKey P g) (g.activeAt S lvl0 hlvl0 u₀) := by
  intro x hx y hy hkeq
  have h1 := (canonLeafKey_le_iff P g x y).mp hkeq.le
  have h2 := (canonLeafKey_le_iff P g y x).mp hkeq.ge
  have hne : (g.nodeAt P.depth le_rfl x).val = (g.nodeAt P.depth le_rfl y).val := by omega
  have hie : (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val =
      (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).val := by omega
  let u := g.nodeAt P.depth le_rfl x
  have hsub : P.InSubtree lvl0 u₀ P.depth u := by
    refine ⟨hlvl0, ?_⟩
    rw [g.ancestorAt_nodeAt hlvl0 le_rfl x]
    exact (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx).2
  have hx_u : x ∈ g.activeAt S P.depth le_rfl u :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
      ⟨(TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx).1, rfl⟩
  have hy_u : y ∈ g.activeAt S P.depth le_rfl u :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
      ⟨(TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy).1, (Fin.ext hne).symm⟩
  exact hinj_leaf u hsub hx_u hy_u (Fin.ext hie)

/-- Canonical list of `g.activeAt S lvl0 hlvl0 u₀` sorted in increasing order of `canonLeafKey`. -/
@[expose] noncomputable def canonLeafSortedList (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (hlvl0 : lvl0 ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) : List (Fin P.paddedUniv) :=
  let A := g.activeAt S lvl0 hlvl0 u₀
  ((A.image (canonLeafKey P g)).sort (· ≤ ·)).filterMap fun k =>
    if h : ∃ x ∈ A, canonLeafKey P g x = k then some h.choose else none

/-- Any injective listing `xk : Fin len → Fin P.paddedUniv` of `g.activeAt S lvl0 hlvl0 u₀` that is
monotone in `canonLeafKey` equals `canonLeafSortedList P g S lvl0 hlvl0 u₀`. -/
theorem list_ofFn_eq_canonLeafSortedList {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hinj_key : Set.InjOn (canonLeafKey P g) (g.activeAt S lvl0 hlvl0 u₀))
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0 u₀)
    (hxk_mono : ∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val →
      canonLeafKey P g (xk k₁) ≤ canonLeafKey P g (xk k₂)) :
    List.ofFn xk = canonLeafSortedList P g S lvl0 hlvl0 u₀ := by
  let A := g.activeAt S lvl0 hlvl0 u₀
  have hmem_ofFn : ∀ x, x ∈ List.ofFn xk ↔ x ∈ A := fun x => by
    dsimp only [A]
    rw [List.mem_ofFn, ← hxk_img, Finset.mem_image]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
  have hp_ofFn :
      (List.ofFn xk).Pairwise fun a b => canonLeafKey P g a < canonLeafKey P g b := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_ofFn] at hi hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hle := hxk_mono ⟨i, hi⟩ ⟨j, hj⟩ hij.le
    have hne : xk ⟨i, hi⟩ ≠ xk ⟨j, hj⟩ := fun he =>
      Nat.ne_of_lt hij (congrArg Fin.val (hxk_inj he))
    have hkne : canonLeafKey P g (xk ⟨i, hi⟩) ≠ canonLeafKey P g (xk ⟨j, hj⟩) := fun hke =>
      hne (hinj_key ((hmem_ofFn _).mp (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩))
        ((hmem_ofFn _).mp (List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩)) hke)
    omega
  let ks := (A.image (canonLeafKey P g)).sort (· ≤ ·)
  let pick : ℕ → Option (Fin P.paddedUniv) := fun k =>
    if h : ∃ x ∈ A, canonLeafKey P g x = k then some h.choose else none
  have hpick_key : ∀ {k a}, pick k = some a → a ∈ A ∧ canonLeafKey P g a = k := by
    intro k a hpk
    dsimp only [pick] at hpk
    split_ifs at hpk with hex
    cases hpk
    exact hex.choose_spec
  have hpick_mem : ∀ x, x ∈ ks.filterMap pick ↔ x ∈ A := fun x => by
    rw [List.mem_filterMap]
    refine ⟨fun ⟨_, _, hpk⟩ => (hpick_key hpk).1, fun hx => ?_⟩
    refine ⟨canonLeafKey P g x, (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hx), ?_⟩
    have hex : ∃ y ∈ A, canonLeafKey P g y = canonLeafKey P g x := ⟨x, hx, rfl⟩
    dsimp only [pick]
    rw [dite_eq_left hex]
    exact congrArg some (hinj_key hex.choose_spec.1 hx hex.choose_spec.2)
  have hks_lt : ks.Pairwise (· < ·) :=
    (((A.image (canonLeafKey P g)).pairwise_sort (· ≤ ·)).and
      ((A.image (canonLeafKey P g)).sort_nodup (· ≤ ·))).imp
      fun ⟨hab, hne⟩ => lt_of_le_of_ne hab hne
  have hp_can : (ks.filterMap pick).Pairwise
      fun a b => canonLeafKey P g a < canonLeafKey P g b :=
    hks_lt.filterMap pick fun _ _ hlt _ ha _ hb =>
      (hpick_key ha).2.symm ▸ (hpick_key hb).2.symm ▸ hlt
  have hperm : (List.ofFn xk).Perm (ks.filterMap pick) :=
    (List.perm_ext_iff_of_nodup (hp_ofFn.imp fun h he => Nat.ne_of_lt h (congrArg _ he))
      (hp_can.imp fun h he => Nat.ne_of_lt h (congrArg _ he))).mpr fun x =>
      (hmem_ofFn x).trans (hpick_mem x).symm
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (Nat.lt_asymm h1 h2).elim) hp_ofFn hp_can

/-- Canonical fiber rank counting elements of `U` strictly below `k` with the same fiber value. -/
@[expose] def canonIdxRank {len : ℕ} (U : Finset (Fin len)) (f : Fin len → ℕ)
    (k : Fin len) : ℕ :=
  (U.filter fun i => i < k ∧ f i = f k).card

/-- For any `k ∈ U`, `canonIdxRank U f k` is strictly less than `U.card`. -/
theorem canonIdxRank_lt_card {len : ℕ} {U : Finset (Fin len)} (f : Fin len → ℕ)
    {k : Fin len} (hk : k ∈ U) :
    canonIdxRank U f k < U.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ U, fun heq => lt_irrefl k (Finset.mem_filter.mp (heq.symm ▸ hk)).2.1⟩)

/-- On equal-fiber indices `i < j` with `i ∈ U`, `canonIdxRank` strictly increases. -/
theorem canonIdxRank_lt_of_lt {len : ℕ} {U : Finset (Fin len)} {f : Fin len → ℕ}
    {i j : Fin len} (hi : i ∈ U) (hij : i < j) (hfeq : f i = f j) :
    canonIdxRank U f i < canonIdxRank U f j := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr
    ⟨i, Finset.mem_filter.mpr ⟨hi, hij, hfeq⟩, fun hm =>
      lt_irrefl i (Finset.mem_filter.mp hm).2.1⟩)
  intro a ha
  obtain ⟨haU, hai, hfa⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨haU, hai.trans hij, hfa.trans hfeq⟩

/-- Canonical bottom-up overflow set after placing the first `rem` levels from `P.depth` upward. -/
@[expose] noncomputable def canonUnplacedDown (P : TreeSchedule) (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) : (rem : ℕ) → rem ≤ P.depth → Finset (Fin len)
  | 0, _ => Finset.univ
  | rem + 1, hrem =>
    let U := canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)
    let m := P.depth - rem
    have hm : m ≤ P.depth := Nat.sub_le _ _
    U.filter fun k => P.tableCap m ≤ canonIdxRank U (fun i => (g.nodeAt m hm (xk i)).val) k

/-- Bottom-up overflow sets shrink monotonically as more levels are placed (`rem₁ ≤ rem₂`). -/
theorem canonUnplacedDown_antitone (P : TreeSchedule) (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) {rem₁ rem₂ : ℕ} (hle : rem₁ ≤ rem₂)
    (hrem₂ : rem₂ ≤ P.depth) :
    canonUnplacedDown P g xk rem₂ hrem₂ ⊆
      canonUnplacedDown P g xk rem₁ (hle.trans hrem₂) := by
  revert hrem₂
  induction rem₂, hle using Nat.le_induction with
  | base => exact fun _ => Finset.Subset.rfl
  | succ r _ ih => exact fun h => (Finset.filter_subset _ _).trans (ih (Nat.le_of_succ_le h))

/-- Canonical waiting-list entry list produced for node `(j, u)` on a sorted item function `xk`. -/
@[expose] noncomputable def rawWaitFromSorted (P : TreeSchedule) (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j)) : List (ℕ × ℕ) :=
  let hrem : P.depth - j + 1 ≤ P.depth :=
    Nat.succ_le_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
      (Nat.lt_of_lt_of_le Nat.zero_lt_two h2j))
  let U_j1 := canonUnplacedDown P g xk (P.depth - j + 1) hrem
  let OV_u := U_j1.filter fun i => g.nodeAt j hj (xk i) = u
  ((List.finRange len).filter fun i => decide (i ∈ OV_u)).reverse.map fun i =>
    ((g.idAt j (Nat.one_le_of_lt h2j) hj (xk i)).val,
      (g.idAt (j - 1) (Nat.le_sub_of_add_le h2j) ((Nat.sub_le j 1).trans hj) (xk i)).val)

/-- `rawWaitFromSorted` depends only on `List.ofFn xk`. -/
theorem rawWaitFromSorted_eq_of_list_eq {P : TreeSchedule} {g : P.SeedAssignment} {len₁ len₂ : ℕ}
    {xk₁ : Fin len₁ → Fin P.paddedUniv} {xk₂ : Fin len₂ → Fin P.paddedUniv}
    (heq : List.ofFn xk₁ = List.ofFn xk₂)
    (j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    rawWaitFromSorted P g xk₁ j h2j hj u = rawWaitFromSorted P g xk₂ j h2j hj u := by
  have hlen : len₁ = len₂ := by
    have h := congrArg List.length heq
    rwa [List.length_ofFn, List.length_ofFn] at h
  subst hlen
  have hfun : xk₁ = xk₂ := funext fun i => by
    have h := congrArg (fun l => l[i.val]?) heq
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left i.isLt, dite_eq_left i.isLt] at h
    exact Option.some.inj h
  subst hfun
  rfl

/-- Canonical waiting-list entries inside `InSubtree lvl0 u₀` for `(P, g, S)`. -/
@[expose] noncomputable def canonSubtreeWaitEntries (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (hlvl0 : lvl0 ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) : WaitEntries :=
  let xs := canonLeafSortedList P g S lvl0 hlvl0 u₀
  let xk : Fin xs.length → Fin P.paddedUniv := fun i => xs[i.val]'i.isLt
  fun j v =>
    if hc : 2 ≤ j ∧ j ≤ P.depth ∧ v < P.numNodes j then
      rawWaitFromSorted P g xk j hc.1 hc.2.1 ⟨v, hc.2.2⟩
    else []

/-- For any injective `canonLeafKey`-monotone listing `xk` of `g.activeAt S lvl0 hlvl0 u₀`,
`canonSubtreeWaitEntries` at every in-range node `(j, u)` equals `rawWaitFromSorted` on `xk`. -/
theorem canonSubtreeWaitEntries_eq_rawWaitFromSorted {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hinj_key : Set.InjOn (canonLeafKey P g) (g.activeAt S lvl0 hlvl0 u₀))
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0 u₀)
    (hxk_mono : ∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val →
      canonLeafKey P g (xk k₁) ≤ canonLeafKey P g (xk k₂))
    {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    canonSubtreeWaitEntries P g S lvl0 hlvl0 u₀ j u.val =
      rawWaitFromSorted P g xk j h2j hj u := by
  dsimp only [canonSubtreeWaitEntries]
  rw [dite_eq_left ⟨h2j, hj, u.isLt⟩]
  exact rawWaitFromSorted_eq_of_list_eq
    (List.ofFn_getElem.trans
      (list_ofFn_eq_canonLeafSortedList hinj_key hxk_inj hxk_img hxk_mono).symm)
    j h2j hj u

/-- Full-tree canonical waiting-list snapshot after initialization or global rehash (`lvl0 = 1` on
every level-`1` root subtree). Completely determined by `(P, g, S)` without `scheme` or history. -/
@[expose] noncomputable def canonFullWait (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) : WaitEntries := fun j v =>
  if hc : 2 ≤ j ∧ j ≤ P.depth ∧ v < P.numNodes j then
    let u₁ := P.ancestorAt (Nat.one_le_of_lt hc.1) ⟨v, hc.2.2⟩
    canonSubtreeWaitEntries P g S 1 (Nat.one_le_of_lt P.two_le_depth) u₁ j v
  else []

/-- At every in-range node `(j, u)` (`2 ≤ j ≤ P.depth`), `canonFullWait` restricts to the
canonical waiting-list snapshot of `u`'s level-`1` root subtree. -/
theorem canonFullWait_eq_canonSubtreeWaitEntries (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j)) :
    canonFullWait P g S j u.val =
      canonSubtreeWaitEntries P g S 1 (Nat.one_le_of_lt P.two_le_depth)
        (P.ancestorAt (Nat.one_le_of_lt h2j) u) j u.val := by
  dsimp only [canonFullWait]
  exact dite_eq_left ⟨h2j, hj, u.isLt⟩

/-- Canonical external-slot level `extLvl r` drained from `(we_pre ℓ₀ u₀)` (plus trailing `1` for
`opMode = 1`) during localized subtree rehash at `2 ≤ ℓ₀`. -/
@[expose] noncomputable def canonDrainedExtLvl (P : TreeSchedule) (g_old : P.SeedAssignment)
    (S_pre : Finset (Fin P.paddedUniv)) (we_pre : WaitEntries) (opMode ℓ₀ : ℕ)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀)) (r : ℕ) : ℕ :=
  let A_pre := g_old.activeAt S_pre ℓ₀ hℓ₀ u₀
  match (we_pre ℓ₀ u₀.val)[r]? with
  | some (idVal, _) =>
    if h : ∃ y ∈ A_pre, (g_old.idAt ℓ₀ h1₀ hℓ₀ y).val = idVal then
      storeLvlOfWaitEntries P g_old we_pre h.choose
    else 1
  | none => if opMode = 1 then 1 else 0

/-- When `(we_pre ℓ₀ u₀.val)[r]?` records an active key `y` at `(ℓ₀, u₀)` and `g_old.idAt ℓ₀` is
injective on `g_old.activeAt S_pre ℓ₀ hℓ₀ u₀`, `canonDrainedExtLvl` recovers
`storeLvlOfWaitEntries P g_old we_pre y`. -/
theorem canonDrainedExtLvl_of_getElem? {P : TreeSchedule} {g_old : P.SeedAssignment}
    {S_pre : Finset (Fin P.paddedUniv)} {we_pre : WaitEntries} {opMode ℓ₀ r idVal prev : ℕ}
    {h1₀ : 1 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ P.depth} {u₀ : Fin (P.numNodes ℓ₀)} {y : Fin P.paddedUniv}
    (hget : (we_pre ℓ₀ u₀.val)[r]? = some (idVal, prev))
    (hinj : Set.InjOn (g_old.idAt ℓ₀ h1₀ hℓ₀) (g_old.activeAt S_pre ℓ₀ hℓ₀ u₀))
    (hy : y ∈ g_old.activeAt S_pre ℓ₀ hℓ₀ u₀)
    (hid : (g_old.idAt ℓ₀ h1₀ hℓ₀ y).val = idVal) :
    canonDrainedExtLvl P g_old S_pre we_pre opMode ℓ₀ h1₀ hℓ₀ u₀ r =
      storeLvlOfWaitEntries P g_old we_pre y := by
  simp only [canonDrainedExtLvl, hget]
  have hex : ∃ w ∈ g_old.activeAt S_pre ℓ₀ hℓ₀ u₀, (g_old.idAt ℓ₀ h1₀ hℓ₀ w).val = idVal :=
    ⟨y, hy, hid⟩
  rw [dite_eq_left hex]
  exact congrArg (storeLvlOfWaitEntries P g_old we_pre)
    (hinj hex.choose_spec.1 hy (Fin.ext (hex.choose_spec.2.trans hid.symm)))

/-- Scheme-independent waiting-list transition for a localized subtree rehash at
`(ℓ₀, nodeAt ℓ₀ key)` with `opMode = 1` (insert) or `opMode = 2` (delete). -/
@[expose] noncomputable def stepWaitSubtreeRehash (P : TreeSchedule)
    (g_old g_new : P.SeedAssignment) (S_old S_new : Finset (Fin P.paddedUniv))
    (we_old : WaitEntries) (opMode ℓ₀ : ℕ) (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (key : Fin P.paddedUniv) : WaitEntries :=
  let u₀ := g_old.nodeAt ℓ₀ hℓ₀ key
  let we_pre :=
    if opMode = 2 ∧ 2 ≤ ℓ₀ then
      stepWaitDeleteAt P we_old ℓ₀ u₀.val (g_old.idAt ℓ₀ h1₀ hℓ₀ key).val
    else we_old
  let S_pre := if opMode = 1 then S_old else S_old.erase key
  let xs := canonLeafSortedList P g_new S_new ℓ₀ hℓ₀ u₀
  let xk : Fin xs.length → Fin P.paddedUniv := fun i => xs[i.val]'i.isLt
  fun j v =>
    if hc : 2 ≤ j ∧ j ≤ P.depth ∧ v < P.numNodes j then
      let u : Fin (P.numNodes j) := ⟨v, hc.2.2⟩
      if P.InSubtree ℓ₀ u₀ j u then
        rawWaitFromSorted P g_new xk j hc.1 hc.2.1 u
      else if hlt : j < ℓ₀ then
        if u = P.ancestorAt hlt.le u₀ then
          let hrem : P.depth - ℓ₀ + 1 ≤ P.depth :=
            Nat.succ_le_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) h1₀)
          let U_ext := canonUnplacedDown P g_new xk (P.depth - ℓ₀ + 1) hrem
          let extLvl := canonDrainedExtLvl P g_old S_pre we_pre opMode ℓ₀ h1₀ hℓ₀ u₀
          let pushed := ((List.finRange xs.length).filter fun i =>
            decide (i ∈ U_ext ∧ extLvl (canonIdxRank U_ext (fun _ => 0) i) < j)).reverse.map
            fun i => ((g_new.idAt j (Nat.one_le_of_lt hc.1) hc.2.1 (xk i)).val,
              (g_new.idAt (j - 1) (Nat.le_sub_of_add_le hc.1) ((Nat.sub_le j 1).trans hc.2.1)
                (xk i)).val)
          let dropIds := (g_old.activeAt S_pre ℓ₀ hℓ₀ u₀).image
            fun y => (g_old.idAt j (Nat.one_le_of_lt hc.1) hc.2.1 y).val
          pushed ++ (we_pre j v).filter fun p => decide (p.1 ∉ dropIds)
        else we_pre j v
      else we_pre j v
    else []

/-- Inside the rebuilt subtree `P.InSubtree ℓ₀ (g_old.nodeAt ℓ₀ hℓ₀ key) j u`,
`stepWaitSubtreeRehash` equals `canonSubtreeWaitEntries` on the new seeds and domain. -/
theorem stepWaitSubtreeRehash_inSubtree (P : TreeSchedule)
    (g_old g_new : P.SeedAssignment) (S_old S_new : Finset (Fin P.paddedUniv))
    (we_old : WaitEntries) (opMode ℓ₀ : ℕ) (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (key : Fin P.paddedUniv) {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j)) (hsub : P.InSubtree ℓ₀ (g_old.nodeAt ℓ₀ hℓ₀ key) j u) :
    stepWaitSubtreeRehash P g_old g_new S_old S_new we_old opMode ℓ₀ h1₀ hℓ₀ key j u.val =
      canonSubtreeWaitEntries P g_new S_new ℓ₀ hℓ₀ (g_old.nodeAt ℓ₀ hℓ₀ key) j u.val := by
  have hc : 2 ≤ j ∧ j ≤ P.depth ∧ u.val < P.numNodes j := ⟨h2j, hj, u.isLt⟩
  simp only [stepWaitSubtreeRehash, canonSubtreeWaitEntries, dite_eq_left hc, Fin.eta,
    ite_eq_left hsub]

/-- Outside the rebuilt subtree and off the strict ancestor path of `u₀ = g_old.nodeAt ℓ₀ hℓ₀ key`,
`stepWaitSubtreeRehash` preserves the pre-rebuild waiting list at every in-range node `(j, u)`. -/
theorem stepWaitSubtreeRehash_outside (P : TreeSchedule)
    (g_old g_new : P.SeedAssignment) (S_old S_new : Finset (Fin P.paddedUniv))
    (we_old : WaitEntries) (opMode ℓ₀ : ℕ) (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (key : Fin P.paddedUniv) {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j))
    (hnot_sub : ¬ P.InSubtree ℓ₀ (g_old.nodeAt ℓ₀ hℓ₀ key) j u)
    (hnot_anc : ∀ hlt : j < ℓ₀, u ≠ P.ancestorAt hlt.le (g_old.nodeAt ℓ₀ hℓ₀ key)) :
    stepWaitSubtreeRehash P g_old g_new S_old S_new we_old opMode ℓ₀ h1₀ hℓ₀ key j u.val =
      (if opMode = 2 ∧ 2 ≤ ℓ₀ then
        stepWaitDeleteAt P we_old ℓ₀ (g_old.nodeAt ℓ₀ hℓ₀ key).val
          (g_old.idAt ℓ₀ h1₀ hℓ₀ key).val
      else we_old) j u.val := by
  dsimp only [stepWaitSubtreeRehash]
  rw [dite_eq_left ⟨h2j, hj, u.isLt⟩, Fin.eta, ite_eq_right hnot_sub]
  by_cases hlt : j < ℓ₀
  · rw [dite_eq_left hlt, ite_eq_right (hnot_anc hlt)]
  · rw [dite_eq_right hlt]

/-! ## Section 3: Non-Vacuity Witness -/

/-- Closed non-vacuity witness exercising bitstream waiting-list extraction (`WaitingListRep`,
`extractWaitList`, `extractWaitList_of_rep`, `extractWaitList_congr`, and in-range
`extractWaitEntries`) and canonical leaf-sorted rebuild definitions and theorems at in-range level
`2` and on a non-empty drained waiting entry (`canonLeafKey_le_iff`, `canonLeafKey_injOn`,
`list_ofFn_eq_canonLeafSortedList`, `canonIdxRank_lt_card`, `canonUnplacedDown_antitone`,
`canonSubtreeWaitEntries_eq_rawWaitFromSorted`, `canonFullWait_eq_canonSubtreeWaitEntries`,
`canonDrainedExtLvl_of_getElem?`, `stepWaitSubtreeRehash_inSubtree`). Full `TreeMemRep` is not
instantiated here. -/
private example :
    ∃ (e : WaitListEnv) (wl : WaitingList e.idCurBits e.idPrevBits e.cap)
      (mem₁ mem₂ : ℕ → ℕ),
      WaitingListRep e wl mem₁ ∧
      extractWaitList e mem₁ = [(3, 5)] ∧
      extractWaitList e mem₁ = extractWaitList e mem₂ ∧
      ∃ (U V n R : ℕ) (h : ValidRegime U V n R 1 1 1 1),
        let P := canonicalSchedule h
        let g : P.SeedAssignment := ⟨fun _ _ _ => default⟩
        let x : Fin P.paddedUniv :=
          ⟨0, Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) P.quotOne_pos⟩
        let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
        let u₁ := g.nodeAt 1 h1d x
        let u₂ := g.nodeAt 2 P.two_le_depth x
        let xk : Fin 1 → Fin P.paddedUniv := fun _ => x
        let we_hit : WaitEntries := fun ℓ v =>
          if ℓ = 1 ∧ v = u₁.val then [((g.idAt 1 le_rfl h1d x).val, 0)] else []
        canonLeafKey P g x ≤ canonLeafKey P g x ∧
        canonIdxRank (Finset.univ : Finset (Fin 1)) (fun _ => 0) ⟨0, Nat.one_pos⟩ < 1 ∧
        canonUnplacedDown P g xk 1 h1d ⊆ canonUnplacedDown P g xk 0 (Nat.zero_le _) ∧
        canonSubtreeWaitEntries P g {x} 1 h1d u₁ 2 u₂.val =
          rawWaitFromSorted P g xk 2 le_rfl P.two_le_depth u₂ ∧
        canonFullWait P g {x} 2 u₂.val =
          rawWaitFromSorted P g xk 2 le_rfl P.two_le_depth u₂ ∧
        stepWaitSubtreeRehash P g g ∅ {x} (fun _ _ => []) 1 1 le_rfl h1d x 2 u₂.val =
          rawWaitFromSorted P g xk 2 le_rfl P.two_le_depth u₂ ∧
        canonDrainedExtLvl P g {x} we_hit 1 1 le_rfl h1d u₁ 0 =
          storeLvlOfWaitEntries P g we_hit x ∧
        extractWaitEntries P 64 0 (fun _ => 0) 2 u₂.val = [] := by
  let e : WaitListEnv := ⟨64, 0, 0, 2, 2, 4, 4⟩
  let wl : WaitingList 4 4 2 :=
    ⟨[(⟨3, by decide⟩, ⟨5, by decide⟩)], by decide, List.nodup_singleton _⟩
  let mem₁ : ℕ → ℕ := fun a => if a = 0 then 1 + 4 * 2 ^ 2 + 5 * 2 ^ 18 else 0
  have hrep : WaitingListRep e wl mem₁ :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      fun j hj => by
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        simp only [wl, List.getElem_cons_zero]
        decide,
      fun j hj => by
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        simp only [wl, List.getElem_cons_zero]
        decide⟩
  let L := thresholdLogN 1 1
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 := by
    rw [← Nat.pow_mul, Nat.mul_comm L, pow_one]
  let h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L,
      le_rfl, by
        have := ValidRegime.four_le_thresholdLogN 1 1
        rw [Nat.log_pow Nat.one_lt_two L]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩
  refine ⟨e, wl, mem₁, writeBitsAt 0 32 8 64 mem₁ 7, hrep, extractWaitList_of_rep hrep,
    extractWaitList_congr fun off wd _ hhi =>
      (readBitsAt_writeBitsAt_of_disjoint (by decide : 0 < 64)
        (Or.inr (Nat.le_trans hhi (by decide : e.waitBitOff + waitSliceBits e ≤ 32))) mem₁ 7).symm,
    2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, h, ?_⟩
  intro P g x h1d u₁ u₂ xk we_hit
  have hmemx {ℓ hℓ u w} (hw : w ∈ g.activeAt {x} ℓ hℓ u) : w = x :=
    Finset.mem_singleton.mp (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hw).1
  have hact : g.activeAt {x} 1 h1d u₁ = {x} := Finset.ext fun y =>
    ⟨fun hy => Finset.mem_singleton.mpr (hmemx hy), fun hy =>
      TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
        ⟨hy, congrArg (g.nodeAt 1 h1d) (Finset.mem_singleton.mp hy)⟩⟩
  have hsub_eq : canonSubtreeWaitEntries P g {x} 1 h1d u₁ 2 u₂.val =
      rawWaitFromSorted P g xk 2 le_rfl P.two_le_depth u₂ :=
    canonSubtreeWaitEntries_eq_rawWaitFromSorted
      (canonLeafKey_injOn fun _ _ _ ha _ hb _ => (hmemx ha).trans (hmemx hb).symm)
      (fun a b _ => Subsingleton.elim a b)
      ((Finset.image_const Finset.univ_nonempty x).trans hact.symm)
      (fun _ _ _ => le_rfl) le_rfl P.two_le_depth u₂
  have hanc : P.ancestorAt (Nat.le_succ 1) u₂ = u₁ :=
    g.ancestorAt_nodeAt (Nat.le_succ 1) P.two_le_depth x
  refine ⟨(canonLeafKey_le_iff P g x x).mpr (Or.inr ⟨rfl, le_rfl⟩),
    (canonIdxRank_lt_card (U := Finset.univ) (fun _ => 0) (Finset.mem_univ _)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin 1)),
    canonUnplacedDown_antitone P g xk (Nat.zero_le 1) h1d, hsub_eq,
    (canonFullWait_eq_canonSubtreeWaitEntries P g {x} le_rfl P.two_le_depth u₂).trans
      (hanc.symm ▸ hsub_eq),
    (stepWaitSubtreeRehash_inSubtree P g g ∅ {x} (fun _ _ => []) 1 1 le_rfl h1d x le_rfl
      P.two_le_depth u₂ ⟨Nat.le_succ 1, hanc⟩).trans hsub_eq,
    canonDrainedExtLvl_of_getElem?
      (congrArg (fun l : List (ℕ × ℕ) => l[0]?) (ite_eq_left ⟨rfl, rfl⟩ : we_hit 1 u₁.val = _))
      (fun _ ha _ hb _ => (hmemx ha).trans (hmemx hb).symm)
      (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨Finset.mem_singleton_self x, rfl⟩) rfl, ?_⟩
  dsimp only [extractWaitEntries, extractWaitList, readBitsAt]
  rw [ite_eq_left ⟨le_rfl, P.two_le_depth, u₂.isLt⟩,
    WordRAM.BitPackedArray.readBitSlice_zero (k := (nodeWaitEnv P 64 0 2 u₂.val).cntBits) rfl rfl,
    List.range_zero, List.map_nil]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort

end
