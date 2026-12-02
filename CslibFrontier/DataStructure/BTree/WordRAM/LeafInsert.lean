/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.DataStructure.BTree.WordRAM.Loops
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Single-Node Leaf, Value-Overwrite, and Singleton-Root Subprograms

Internal Word-RAM subroutines used privately by `InsertLoop` and `Insert` (never re-exported
publicly by `CslibFrontier.DataStructure.BTree.WordRAM`):

* `leafInsertCode` (`leafInsertCode_spec`): shift-inserts `(k, v)` into a non-full leaf node `u`
  (`memInsertLeaf`).
* `overwriteValCode` (`overwriteValCode_spec`): overwrites the value at slot `slot` of node `u` in
  place (`memOverwriteVal`).
* `initSingleCode` (`initSingleCode_spec`): initializes node `0` as a singleton leaf root `(k, v)`
  when inserting into an empty arena (`memInitSingle`).
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

private def leafInsertPre1 : Code .standard 20 := ram[
  rDst ← rNumK;
  rLim ← rNumK - rSlot ]

private def leafInsertPre2 : Code .standard 20 := ram[
  rSrc ← rSrc + rDeg;
  rSrc ← rSrc + rDeg;
  rSrc ← rSrc - rOne ]

private def leafInsertPost : Code .standard 20 := ram[
  rTmp1 ← rSrc + rSlot;
  *rTmp1 ← rVal;
  rSrc ← rSrc - rDeg;
  rSrc ← rSrc - rDeg;
  rSrc ← rSrc + rOne;
  rTmp1 ← rSrc + rSlot;
  *rTmp1 ← rKey;
  rSrc ← rSrc - rOne;
  rTmp1 ← rNumK + rOne;
  *rSrc ← rTmp1;
  rActive ← #0 ]

/-- Shift-insert `(rKey, rVal)` at `rSlot` in non-full leaf `rCur` (`memInsertLeaf`). -/
def leafInsertCode : Code .standard 20 := ram[
  ⟪leafInsertPre1⟫;
  ⟪shiftLoop⟫;
  ⟪leafInsertPre2⟫;
  ⟪shiftLoop⟫;
  ⟪leafInsertPost⟫ ]

/-- Specification of `leafInsertCode`, realizing `memInsertLeaf base t u m slot k v` in
`36 * t + 22` instructions. -/
theorem leafInsertCode_spec {w base capNodes t u m slot k v : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hm_le : m ≤ 2 * t - 2) (hslot : slot ≤ m)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (ho : x.regs rOne = 1) (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hkey : x.regs rKey = k) (hval : x.regs rVal = v)
    (hnk : x.regs rNumK = m) (hslot_reg : x.regs rSlot = slot)
    (hsrc : x.regs rSrc = nodeAddr base t u + 2) :
    ∃ y, ExecWithin w leafInsertCode x y (36 * t + 22) ∧
      y.Bounded w ∧
      y.mem = memInsertLeaf base t u m slot k v x.mem ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint x.mem y.mem ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧ y.regs rZero = x.regs rZero ∧
      y.regs rActive = 0 := by
  set au := nodeAddr base t u
  have hau_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hav_eq : au + 2 + t + t - 1 = au + (2 * t + 1) := by omega
  have hak_back : au + (2 * t + 1) - t - t + 1 = au + 2 := by omega
  have hau1_back : au + 2 - 1 = au + 1 := by omega
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  wram_exec * [leafInsertCode, leafInsertPre1]
  wram_call (shiftLoop_spec (arrBase := au + 2) (upper := m) (count := m - slot))
    with x₂ ⟨hb₂, hmem₂, hreg₂⟩
  case hbdd => wram_bounded <;> fits
  simp only [Data.set_mem] at hmem₂
  wram_exec * [leafInsertPre2, hav_eq]
  wram_call (shiftLoop_spec (arrBase := au + (2 * t + 1)) (upper := m) (count := m - slot))
    with x₄ ⟨hb₄, hmem₄, hreg₄⟩
  case hbdd => wram_bounded <;> fits
  simp only [Data.set_mem] at hmem₄
  wram_exec * [leafInsertPost, hak_back, hau1_back]
  refine fun hb => ⟨by omega, hb, mem_and_modifies ?_
    (fun a ha => memInsertLeaf_outside ht hm_le hslot x.mem a
      (outside_node_of_not_mem_arena hu_cap ha))
    (by wram_simp *)⟩
  dsimp only [memInsertLeaf, au]
  wram_simp [hmem₄, hmem₂]
  rw [Function.update_comm
    (by omega : nodeAddr base t u + (2 * t + 1) + slot ≠ nodeAddr base t u + 2 + slot)]

/-- Overwrite value slot `rSlot` of node `rCur` with `rVal` and stop the descent loop. -/
@[expose] def overwriteValCode : Code .standard 20 := ram[
  rTmp1 ← rCur * rStride;
  rTmp1 ← rBase + rTmp1;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rSlot;
  *rTmp1 ← rVal;
  rActive ← #0 ]

/-- Specification of `overwriteValCode`, realizing `memOverwriteVal base t u slot v` in `10`
instructions. -/
theorem overwriteValCode_spec {w base capNodes t u slot v : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hslot : slot < 2 * t - 1)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (ho : x.regs rOne = 1) (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hcur : x.regs rCur = u)
    (hslot_reg : x.regs rSlot = slot) (hval : x.regs rVal = v) :
    ∃ y, ExecWithin w overwriteValCode x y 10 ∧
      y.Bounded w ∧
      y.mem = memOverwriteVal base t u slot v x.mem ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint x.mem y.mem ∧
      y.regs rZero = x.regs rZero ∧
      y.regs rBase = base ∧
      y.regs rDeg = t ∧
      y.regs rActive = 0 := by
  have hau_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hna := nodeAddr_eq_add base t u
  have h2t : nodeAddr base t u + t + t + 1 = nodeAddr base t u + (2 * t + 1) := by omega
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  wram_exec * [overwriteValCode, hna, h2t]
  refine fun hb => ⟨by omega, hb, by wram_simp [memOverwriteVal], ?_, by wram_simp *⟩
  have hb_lo := base_lt_nodeAddr base t u 0
  wram_simp
  exact Modifies.write_of_owns (n := arenaWords t capNodes) ⟨by omega, by omega⟩ v

/-- Allocate node `0` as a singleton leaf root `(rKey, rVal)` when `cnt = 0` (`memInitSingle`). -/
def initSingleCode : Code .standard 20 := ram[
  rTmp1 ← rBase + rOne;
  rTmp1 ← rTmp1 + rOne;
  *rTmp1 ← rOne;
  rTmp2 ← rTmp1 + rOne;
  *rTmp2 ← rOne;
  rTmp2 ← rTmp2 + rOne;
  *rTmp2 ← rKey;
  rTmp2 ← rTmp1 + rDeg;
  rTmp2 ← rTmp2 + rDeg;
  rTmp2 ← rTmp2 + rOne;
  *rTmp2 ← rVal;
  *rBase ← rZero;
  rTmp1 ← rBase + rOne;
  *rTmp1 ← rOne ]

/-- Specification of `initSingleCode`, realizing `memInitSingle base t k v` in `14` instructions. -/
theorem initSingleCode_spec {w base capNodes t k v : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hcap : 1 ≤ capNodes)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hkey : x.regs rKey = k) (hval : x.regs rVal = v) :
    ∃ y, ExecWithin w initSingleCode x y 14 ∧
      y.Bounded w ∧
      y.mem = memInitSingle base t k v x.mem ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint x.mem y.mem ∧
      y.regs rBase = base ∧
      y.regs rDeg = t := by
  have ha0_eq : base + 1 + 1 = nodeAddr base t 0 := by simp only [nodeAddr]; omega
  have hb_lo := base_lt_nodeAddr base t 0 0
  have ha0_le := nodeAddr_add_le_arena (base := base) (capNodes := capNodes) (u := 0) (by omega)
    (o := 6 * t) le_rfl
  have h2t1 : nodeAddr base t 0 + t + t + 1 = nodeAddr base t 0 + (2 * t + 1) := by omega
  have ha02 : nodeAddr base t 0 + 1 + 1 = nodeAddr base t 0 + 2 := by omega
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  wram_exec * [initSingleCode, ha0_eq, h2t1, ha02]
  refine fun hb => ⟨by omega, hb, by wram_simp [memInitSingle], ?_, by wram_simp *⟩
  intro addr hnot
  simp only [Data.set_mem, Data.write_mem]
  repeat rw [Function.update_of_ne fun heq => hnot <| by
    simp only [Block.mem_footprint, Block.Owns] at heq ha0_le ⊢; omega]

theorem not_readsWidth_leafInsertCode : ¬leafInsertCode.ReadsWidth := by
  simp [leafInsertCode, leafInsertPre1, leafInsertPre2, leafInsertPost,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_readsWidth_shiftLoop]

theorem isRandFree_leafInsertCode : leafInsertCode.IsRandFree := by
  simp [leafInsertCode, leafInsertPre1, leafInsertPre2, leafInsertPost,
    Code.IsRandFree, isRandFree_shiftLoop]

theorem not_readsWidth_overwriteValCode : ¬overwriteValCode.ReadsWidth := by decide
theorem isRandFree_overwriteValCode : overwriteValCode.IsRandFree := by decide
theorem not_readsWidth_initSingleCode : ¬initSingleCode.ReadsWidth := by decide
theorem isRandFree_initSingleCode : initSingleCode.IsRandFree := by decide

end Cslib.DataStructure.BTree.WordRAM
