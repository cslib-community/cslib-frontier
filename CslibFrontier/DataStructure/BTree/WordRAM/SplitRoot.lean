/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.DataStructure.BTree.WordRAM.Loops
import CslibFrontier.DataStructure.BTree.WordRAM.CopyUpper
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Proactive Full-Root Split Subprogram (`splitRootCode`)

Internal Word-RAM subroutine used privately by `Insert` (never re-exported publicly by
`CslibFrontier.DataStructure.BTree.WordRAM`): splits a full `(2 * t - 1)`-key root `oldRoot` into
`oldRoot` and newly allocated sibling `cnt`, and writes a new `1`-key internal root at `cnt + 1`
(`memSplitRoot`).
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

private def splitRootPost : Code .standard 20 := ram[
  rCur ← rCnt + rOne;
  rDst ← rCur * rStride;
  rDst ← rBase + rDst;
  rDst ← rDst + rOne;
  rDst ← rDst + rOne;
  *rDst ← rZero;
  rTmp1 ← rDst + rOne;
  *rTmp1 ← rOne;
  rSrc ← rChild * rStride;
  rSrc ← rBase + rSrc;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rLim ← rDeg - rOne;
  rTmp1 ← rSrc + rOne;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rLim;
  rTmp2 ← *rTmp1;
  rTmp1 ← rDst + rOne;
  rTmp1 ← rTmp1 + rOne;
  *rTmp1 ← rTmp2;
  rTmp1 ← rSrc + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rLim;
  rTmp2 ← *rTmp1;
  rTmp1 ← rDst + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rOne;
  *rTmp1 ← rTmp2;
  rTmp1 ← rDst + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  *rTmp1 ← rChild;
  rTmp1 ← rTmp1 + rOne;
  *rTmp1 ← rCnt;
  *rBase ← rCur;
  rCnt ← rCur + rOne;
  rTmp1 ← rBase + rOne;
  *rTmp1 ← rCnt ]

/-- Split full root `rChild = oldRoot` into `oldRoot` and `cnt`, creating a new `1`-key root at
`cnt + 1` (`memSplitRoot`). -/
def splitRootCode : Code .standard 20 := ram[
  ⟪copyUpperCode⟫;
  ⟪splitRootPost⟫ ]

/-- Specification of `splitRootCode`, realizing `memSplitRoot base t oldRoot cnt` in `21 * t + 88`
instructions. -/
theorem splitRootCode_spec {w base capNodes t oldRoot cnt : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hr_lt : oldRoot < cnt) (hcap : cnt + 2 ≤ capNodes)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz0 : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t)
    (hchild : x.regs rChild = oldRoot) (hcnt : x.regs rCnt = cnt) :
    ∃ y, ExecWithin w splitRootCode x y (21 * t + 88) ∧
      y.Bounded w ∧
      y.mem = memSplitRoot base t oldRoot cnt x.mem ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint x.mem y.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧ y.regs rStride = 6 * t ∧
      y.regs rKey = x.regs rKey ∧ y.regs rVal = x.regs rVal ∧
      y.regs rCur = cnt + 1 ∧ y.regs rCnt = cnt + 2 := by
  have hsep_rc := nodeAddr_add_le_of_lt (base := base) (t := t) hr_lt
  have hsep_rn := nodeAddr_add_le_of_lt (base := base) (t := t) (by omega : oldRoot < cnt + 1)
  have har_le := nodeAddr_add_le_arena (base := base) (capNodes := capNodes) (u := cnt + 1)
    (by omega) (o := 6 * t) le_rfl
  have hac_le := nodeAddr_add_le_arena (base := base) (capNodes := capNodes) (u := oldRoot)
    (by omega) (o := 6 * t) le_rfl
  have hcap_aw : base + 2 + capNodes ≤ base + arenaWords t capNodes := by
    have : capNodes ≤ capNodes * nodeStride t :=
      Nat.le_mul_of_pos_right _ (by simp only [nodeStride]; omega)
    simp only [arenaWords]; omega
  have hna_r := nodeAddr_eq_add base t (cnt + 1)
  have hna_c := nodeAddr_eq_add base t oldRoot
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  unfold splitRootCode
  wram_call (copyUpperCode_spec (capNodes := capNodes) ht)
    with x₁ ⟨-, hmem₁, hmod₁, hz₁, hkeep₁⟩
  have hk_med : x₁.mem (nodeAddr base t oldRoot + 2 + (t - 1)) =
      keyAt base t x.mem oldRoot (t - 1) := by
    simp only [keyAt, hmem₁, Nat.add_assoc]
    exact memCopyUpper_at_c hsep_rc (2 + (t - 1)) (by omega) (by omega) x.mem
  have hv_med : x₁.mem (nodeAddr base t oldRoot + (2 * t + 1) + (t - 1)) =
      valAt base t x.mem oldRoot (t - 1) := by
    simp only [valAt, hmem₁, Nat.add_assoc]
    exact memCopyUpper_at_c hsep_rc (2 * t + (1 + (t - 1))) (by omega) (by omega) x.mem
  set ar := nodeAddr base t (cnt + 1)
  set ac := nodeAddr base t oldRoot
  wram_exec * [splitRootPost, hna_r, hna_c, hk_med, hv_med,
    (by omega : ac + t + t + 1 = ac + (2 * t + 1)),
    (by omega : ar + t + t + 1 = ar + (2 * t + 1)),
    (by omega : ar + t + t + t + t = ar + 4 * t),
    (by omega : ac + 1 + 1 + (t - 1) = ac + 2 + (t - 1)),
    (by omega : ar + 1 + 1 = ar + 2),
    (by omega : cnt + 1 + 1 = cnt + 2)]
  refine fun hb => ⟨by omega, hb, mem_and_modifies
    (by dsimp only [memSplitRoot, ar]; wram_simp [← hmem₁]) ?_ (by wram_simp *)⟩
  have hmod₂ : Modifies (Block.mk base (arenaWords t capNodes)).footprint x₁.mem
      (memSplitRoot base t oldRoot cnt x.mem) := by
    intro addr hnot
    have hb_lo : base + 1 < ar := base_lt_nodeAddr base t (cnt + 1) 0
    dsimp only [memSplitRoot]
    repeat rw [Function.update_of_ne fun heq => hnot <| by
      simp only [Block.mem_footprint, Block.Owns] at heq har_le ⊢; omega]
    rw [← hmem₁]
  simpa only [Finset.union_self] using hmod₁.trans hmod₂

theorem not_readsWidth_splitRootCode : ¬splitRootCode.ReadsWidth := by
  simp [splitRootCode, splitRootPost, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    not_readsWidth_copyUpperCode]

theorem isRandFree_splitRootCode : splitRootCode.IsRandFree := by
  simp [splitRootCode, splitRootPost, Code.IsRandFree, isRandFree_copyUpperCode]

end Cslib.DataStructure.BTree.WordRAM
