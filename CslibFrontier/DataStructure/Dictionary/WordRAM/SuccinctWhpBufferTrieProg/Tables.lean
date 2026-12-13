/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Helpers
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame

/-!
# Buffer-Trie Table Views

Internal module imported privately by `SuccinctWhpBufferTrieProg` submodules.

`BufTables` records the header counters `na`, `ia`, the child table `cht`, and the flat metadata
and item tables `mdt`, `itt` held at `rt` in memory `mem`; each write updates one component by
`Function.update` (`BufTables.writeHdrNA`, …, `BufTables.writeItems`), and `BufTables.memRep`
reassembles `rt.MemRep`. `bufReadItemPairRtProg_step` is the matching item-pair read step.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufTables`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufTables.of_rep`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufTables.writeHdrNA`,
  `BufTables.writeHdrIA`, `BufTables.writeChild`, `BufTables.writeMeta`, `BufTables.writeItems`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufTables.memRep`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufReadItemPairRtProg_step`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-! ## Table views of a buffer trie -/

/-- `mem` holds the header words `na`, `ia`, the child table `cht` (indexed by node and
character) and the flat metadata and item tables `mdt`, `itt` of the buffer trie
laid out by `rt`. -/
structure BufTables (rt : BufRt) (na ia : ℕ) (cht : ℕ → ℕ → ℕ)
    (mdt itt mem : ℕ → ℕ) : Prop where
  /-- The node-allocation header word. -/
  hdrNA_eq : mem (rt.base + rt.hdrNA) = na
  /-- The item-allocation header word. -/
  hdrIA_eq : mem (rt.base + rt.hdrIA) = ia
  /-- The child table. -/
  child_eq : ∀ u < rt.maxNodes, ∀ ch < rt.powBChar, rt.rdChild mem u ch = cht u ch
  /-- The metadata table. -/
  meta_eq : ∀ i < rt.metaEntries, rt.rdMeta mem i = mdt i
  /-- The item table. -/
  items_eq : ∀ i < rt.itemsEntries, rt.rdItems mem i = itt i

namespace BufTables

variable {rt : BufRt} {na ia : ℕ} {cht : ℕ → ℕ → ℕ} {mdt itt mem : ℕ → ℕ}

/-- The tables of a represented trie: its header counters and child table, and the raw metadata
and item tables. -/
theorem of_rep {tr : BufTrie} (hrep : rt.MemRep tr mem) :
    BufTables rt tr.nodeAlloc tr.itemAlloc tr.trieChild (rt.rdMeta mem) (rt.rdItems mem) mem :=
  ⟨hrep.2.2.1, hrep.2.2.2.1, hrep.2.2.2.2.1, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Writing the node-allocation header word. -/
theorem writeHdrNA {w : ℕ} (hv : rt.Valid w) (hT : BufTables rt na ia cht mdt itt mem) (v : ℕ) :
    BufTables rt v ia cht mdt itt (Function.update mem (rt.base + rt.hdrNA) v) := by
  have hw := hv.hw_pos
  have hne := hv.hhdrNe
  have hna := hv.hhdrNA
  have hcm := hv.hdisjCM
  have hmi := hv.hdisjMI
  exact ⟨Function.update_self .., (Function.update_of_ne (by omega) _ _).trans hT.hdrIA_eq,
    fun u hu ch hch => (readPacked_update_outside hw (mul_add_lt_mul_bound hu hch)
      (Or.inl (by omega))).trans (hT.child_eq u hu ch hch),
    fun i hi => (readPacked_update_outside hw hi (Or.inl (by omega))).trans (hT.meta_eq i hi),
    fun i hi => (readPacked_update_outside hw hi (Or.inl (by omega))).trans (hT.items_eq i hi)⟩

/-- Writing the item-allocation header word. -/
theorem writeHdrIA {w : ℕ} (hv : rt.Valid w) (hT : BufTables rt na ia cht mdt itt mem) (v : ℕ) :
    BufTables rt na v cht mdt itt (Function.update mem (rt.base + rt.hdrIA) v) := by
  have hw := hv.hw_pos
  have hne := hv.hhdrNe
  have hia := hv.hhdrIA
  have hcm := hv.hdisjCM
  have hmi := hv.hdisjMI
  exact ⟨(Function.update_of_ne (by omega) _ _).trans hT.hdrNA_eq, Function.update_self ..,
    fun u hu ch hch => (readPacked_update_outside hw (mul_add_lt_mul_bound hu hch)
      (Or.inl (by omega))).trans (hT.child_eq u hu ch hch),
    fun i hi => (readPacked_update_outside hw hi (Or.inl (by omega))).trans (hT.meta_eq i hi),
    fun i hi => (readPacked_update_outside hw hi (Or.inl (by omega))).trans (hT.items_eq i hi)⟩

/-- Writing child entry `(u, ch)`. -/
theorem writeChild {w : ℕ} (hv : rt.Valid w) (hT : BufTables rt na ia cht mdt itt mem)
    {u ch v : ℕ} (hu : u < rt.maxNodes) (hch : ch < rt.powBChar) (hv_lt : v < 2 ^ rt.gBits) :
    BufTables rt na ia (Function.update cht u (Function.update (cht u) ch v)) mdt itt
      (writePacked (rt.base + rt.offChild) rt.gBits rt.w mem (u * rt.powBChar + ch) v) := by
  have hw := hv.hw_pos
  have hna := hv.hhdrNA
  have hia := hv.hhdrIA
  have hcm := hv.hdisjCM
  have hmi := hv.hdisjMI
  dsimp only [BufRt.childEntries] at hcm
  dsimp only [BufRt.metaEntries] at hmi
  have hidx := mul_add_lt_mul_bound hu hch
  have hch_b : ch < 2 ^ rt.bChar := lt_of_lt_of_eq hch hv.hpowBChar
  refine ⟨(writePacked_outside hw _ hidx _ (by omega)).trans hT.hdrNA_eq,
    (writePacked_outside hw _ hidx _ (by omega)).trans hT.hdrIA_eq, fun u' hu' ch' hch' => ?_,
    fun i hi => (readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))).trans
      (hT.meta_eq i hi),
    fun i hi => (readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))).trans
      (hT.items_eq i hi)⟩
  by_cases h : u' = u ∧ ch' = ch
  · obtain ⟨rfl, rfl⟩ := h
    dsimp only [BufRt.rdChild]
    rw [readPacked_writePacked_self _ _ _ _ _ hv_lt, Function.update_self, Function.update_self]
  · have hch'_b : ch' < 2 ^ rt.bChar := lt_of_lt_of_eq hch' hv.hpowBChar
    dsimp only [BufRt.rdChild]
    rw [hv.hpowBChar]
    rw [readPacked_writePacked_of_ne hw _ (mt (child_idx_eq_iff hch'_b hch_b).mp h),
      ← hv.hpowBChar]
    change rt.rdChild mem u' ch' = _
    rw [hT.child_eq u' hu' ch' hch']
    by_cases hu' : u' = u
    · subst hu'
      rw [Function.update_self, Function.update_of_ne fun h' => h ⟨rfl, h'⟩]
    · rw [Function.update_of_ne hu']

/-- Writing metadata entry `i`. -/
theorem writeMeta {w : ℕ} (hv : rt.Valid w) (hT : BufTables rt na ia cht mdt itt mem)
    {i v : ℕ} (hi : i < rt.metaEntries) (hv_lt : v < 2 ^ rt.gBits) :
    BufTables rt na ia cht (Function.update mdt i v) itt
      (writePacked (rt.base + rt.offMeta) rt.gBits rt.w mem i v) := by
  have hw := hv.hw_pos
  have hna := hv.hhdrNA
  have hia := hv.hhdrIA
  have hcm := hv.hdisjCM
  have hmi := hv.hdisjMI
  dsimp only [BufRt.childEntries] at hcm
  dsimp only [BufRt.metaEntries] at hmi hi
  exact ⟨(writePacked_outside hw _ hi _ (by omega)).trans hT.hdrNA_eq,
    (writePacked_outside hw _ hi _ (by omega)).trans hT.hdrIA_eq,
    fun u hu ch hch => (readPacked_writePacked_disjoint hw (mul_add_lt_mul_bound hu hch) hi
      (Or.inl (by omega))).trans (hT.child_eq u hu ch hch),
    fun j hj => readPacked_writePacked_update hw hv_lt (hT.meta_eq j hj),
    fun j hj => (readPacked_writePacked_disjoint hw hj hi (Or.inr (by omega))).trans
      (hT.items_eq j hj)⟩

/-- Writing item-table entry `i`. -/
theorem writeItems {w : ℕ} (hv : rt.Valid w) (hT : BufTables rt na ia cht mdt itt mem)
    {i v : ℕ} (hi : i < rt.itemsEntries) (hv_lt : v < 2 ^ rt.gBits) :
    BufTables rt na ia cht mdt (Function.update itt i v)
      (writePacked (rt.base + rt.offItems) rt.gBits rt.w mem i v) := by
  have hw := hv.hw_pos
  have hna := hv.hhdrNA
  have hia := hv.hhdrIA
  have hcm := hv.hdisjCM
  have hmi := hv.hdisjMI
  dsimp only [BufRt.childEntries] at hcm
  dsimp only [BufRt.metaEntries] at hmi
  dsimp only [BufRt.itemsEntries] at hi
  exact ⟨(writePacked_outside hw _ hi _ (by omega)).trans hT.hdrNA_eq,
    (writePacked_outside hw _ hi _ (by omega)).trans hT.hdrIA_eq,
    fun u hu ch hch => (readPacked_writePacked_disjoint hw (mul_add_lt_mul_bound hu hch) hi
      (Or.inl (by omega))).trans (hT.child_eq u hu ch hch),
    fun j hj => by
      dsimp only [BufRt.metaEntries] at hj
      exact (readPacked_writePacked_disjoint hw hj hi (Or.inl (by omega))).trans
        (hT.meta_eq j hj),
    fun j hj => readPacked_writePacked_update hw hv_lt (hT.items_eq j hj)⟩

/-- A memory whose tables agree with `tr` on its allocated nodes and items satisfies `rt.MemRep`. -/
theorem memRep {tr : BufTrie} (hT : BufTables rt tr.nodeAlloc tr.itemAlloc cht mdt itt mem)
    (hna : tr.nodeAlloc ≤ rt.maxNodes) (hia : tr.itemAlloc ≤ rt.qEp)
    (hch : ∀ u < rt.maxNodes, ∀ ch < rt.powBChar, cht u ch = tr.trieChild u ch)
    (hpar : ∀ u, 1 ≤ u → u < tr.nodeAlloc →
      mdt (4 * u) = tr.nodeParent u ∧ mdt (4 * u + 1) = tr.nodeChar u)
    (hlf : ∀ u < tr.nodeAlloc, mdt (4 * u + 2) = tr.nodeLeafItem u ∧
      (tr.nodeLeafItem u ≠ 0 → mdt (4 * u + 3) = tr.nodeActive u))
    (hit : ∀ id < tr.itemAlloc, itt id = tr.itemLeaf id ∧
      itt (rt.qEp + id) = tr.itemBucket id ∧ itt (2 * rt.qEp + id) = tr.itemLoc id) :
    rt.MemRep tr mem := by
  refine ⟨hna, hia, hT.hdrNA_eq, hT.hdrIA_eq,
    fun u hu ch hc => (hT.child_eq u hu ch hc).trans (hch u hu ch hc), fun u hu1 hu => ?_,
    fun u hu => ?_, fun j hj => ?_⟩
  · rw [hT.meta_eq _ (by
        dsimp only [BufRt.metaEntries]
        omega),
      hT.meta_eq _ (by
        dsimp only [BufRt.metaEntries]
        omega)]
    exact hpar u hu1 hu
  · rw [hT.meta_eq _ (by
        dsimp only [BufRt.metaEntries]
        omega),
      hT.meta_eq _ (by
        dsimp only [BufRt.metaEntries]
        omega)]
    exact hlf u hu
  · rw [hT.items_eq _ (by
        dsimp only [BufRt.itemsEntries]
        omega),
      hT.items_eq _ (by
        dsimp only [BufRt.itemsEntries]
        omega),
      hT.items_eq _ (by
        dsimp only [BufRt.itemsEntries]
        omega)]
    exact hit j hj

end BufTables

/-! ## Reading an item's payload -/

/-- `bufReadItemPairRtProg` reads item `id`'s bucket and local coordinate from the item table
without changing the state. -/
theorem bufReadItemPairRtProg_step {w : ℕ} {rt : BufRt} {id b loc : ℕ} {s : Memory.State}
    (hv : rt.Valid w) (hid : id < rt.qEp)
    (hb : rt.rdItems s.mem (rt.qEp + id) = b)
    (hloc : rt.rdItems s.mem (2 * rt.qEp + id) = loc) :
    CostBoundedStep w rt.endAddr s (bufReadItemPairRtProg (rt, id)) s (1, (b, loc)) 4 := by
  obtain rfl := hv.hwEq
  have hi_seg := rt.items_seg_le_end
  rw [bufReadItemPairRtProg_eq]
  simp only [pure_bind]
  exact .mono ((CostBoundedStep.readPackedGen hv.hw_pos
      (show rt.qEp + id < 6 * rt.qEp + 6 by omega) hi_seg hb).bind
    ((CostBoundedStep.readPackedGen hv.hw_pos
      (show 2 * rt.qEp + id < 6 * rt.qEp + 6 by omega) hi_seg hloc).bind (.pure s _)))

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
