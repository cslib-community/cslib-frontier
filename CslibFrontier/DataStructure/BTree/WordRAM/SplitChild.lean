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
# Proactive Full-Child Split Subprogram (`splitChildCode`)

Internal Word-RAM subroutine used privately by `InsertLoop` (never re-exported publicly by
`CslibFrontier.DataStructure.BTree.WordRAM`): splits a full `(2 * t - 1)`-key child `c` of a
non-full internal parent `u` at child index `slot`, shifting parent keys/values/children and
promoting the median key into `u` (`memSplitChild`).
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

private def splitChildPre1 : Code .standard 20 := ram[
  rSrc ← rCur * rStride;
  rSrc ← rBase + rSrc;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rDst ← rNumK;
  rLim ← rNumK - rSlot ]

private def splitChildPre2 : Code .standard 20 := ram[
  rSrc ← rSrc + rDeg;
  rSrc ← rSrc + rDeg;
  rSrc ← rSrc - rOne ]

private def splitChildPre3 : Code .standard 20 := ram[
  rSrc ← rSrc + rDeg;
  rSrc ← rSrc + rDeg;
  rSrc ← rSrc - rOne;
  rDst ← rNumK + rOne ]

private def splitChildPost : Code .standard 20 := ram[
  rSrc ← rChild * rStride;
  rSrc ← rBase + rSrc;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rDst ← rCur * rStride;
  rDst ← rBase + rDst;
  rDst ← rDst + rOne;
  rDst ← rDst + rOne;
  rLim ← rDeg - rOne;
  rTmp1 ← rSrc + rOne;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rLim;
  rTmp2 ← *rTmp1;
  rTmp1 ← rDst + rOne;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rSlot;
  *rTmp1 ← rTmp2;
  rTmp1 ← rSrc + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rLim;
  rTmp2 ← *rTmp1;
  rTmp1 ← rDst + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rSlot;
  *rTmp1 ← rTmp2;
  rTmp1 ← rDst + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rSlot;
  rTmp1 ← rTmp1 + rOne;
  *rTmp1 ← rCnt;
  rNumK ← rNumK + rOne;
  rTmp1 ← rDst + rOne;
  *rTmp1 ← rNumK;
  rCnt ← rCnt + rOne;
  rTmp1 ← rBase + rOne;
  *rTmp1 ← rCnt ]

private def splitChildShifts : Code .standard 20 := ram[
  ⟪splitChildPre1⟫;
  ⟪shiftLoop⟫;
  ⟪splitChildPre2⟫;
  ⟪shiftLoop⟫;
  ⟪splitChildPre3⟫;
  ⟪shiftLoop⟫ ]

/-- Split full child `rChild = c` of non-full internal parent `rCur = u` at child slot `rSlot`
(`memSplitChild`). -/
def splitChildCode : Code .standard 20 := ram[
  ⟪copyUpperCode⟫;
  ⟪splitChildShifts⟫;
  ⟪splitChildPost⟫ ]

/-- Specification of `splitChildCode`, realizing `memSplitChild base t u m slot c cnt` in
`75 * t + 115` instructions. -/
theorem splitChildCode_spec {w base capNodes t u m slot c cnt : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_lt : u < cnt) (hc_lt : c < cnt) (huc : u ≠ c) (hcap : cnt + 1 ≤ capNodes)
    (hm_le : m ≤ 2 * t - 2) (hslot : slot ≤ m)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz0 : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t)
    (hcur : x.regs rCur = u) (hnk : x.regs rNumK = m)
    (hslot_reg : x.regs rSlot = slot) (hchild : x.regs rChild = c) (hcnt : x.regs rCnt = cnt) :
    ∃ y, ExecWithin w splitChildCode x y (75 * t + 115) ∧
      y.Bounded w ∧
      y.mem = memSplitChild base t u m slot c cnt x.mem ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint x.mem y.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧ y.regs rStride = 6 * t ∧
      y.regs rKey = x.regs rKey ∧ y.regs rVal = x.regs rVal ∧
      y.regs rActive = x.regs rActive ∧
      y.regs rCur = u ∧ y.regs rSlot = slot ∧ y.regs rChild = c ∧
      y.regs rNumK = m + 1 ∧ y.regs rCnt = cnt + 1 := by
  have hna_u := nodeAddr_eq_add base t u
  have hna_c := nodeAddr_eq_add base t c
  set au := nodeAddr base t u
  set ac := nodeAddr base t c
  have hsep_uc : au + 6 * t ≤ ac ∨ ac + 6 * t ≤ au := nodeAddr_sep base t huc
  have hsep_cz := nodeAddr_add_le_of_lt (base := base) (t := t) hc_lt
  have hau_le := nodeAddr_add_le_arena (base := base) (capNodes := capNodes) (u := u)
    (by omega) (o := 6 * t) le_rfl
  have hac_le := nodeAddr_add_le_arena (base := base) (capNodes := capNodes) (u := c)
    (by omega) (o := 6 * t) le_rfl
  have hcap_le : base + 2 + capNodes ≤ base + arenaWords t capNodes := by
    have : capNodes ≤ capNodes * nodeStride t :=
      Nat.le_mul_of_pos_right _ (by simp only [nodeStride]; omega)
    simp only [arenaWords]; omega
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  unfold splitChildCode
  wram_call (copyUpperCode_spec (capNodes := capNodes) ht)
    with x₁ ⟨hb₁, hmem₁, -, hz₁, hkeep₁⟩
  wram_exec * [splitChildShifts, splitChildPre1, hna_u]
  wram_call (shiftLoop_spec (arrBase := au + 2) (upper := m) (count := m - slot))
    with x₃ ⟨hb₃, hmem₃, hreg₃⟩
  case hbdd => wram_bounded <;> fits
  simp only [Data.set_mem] at hmem₃
  wram_exec * [splitChildPre2, (by omega : au + 2 + t + t - 1 = au + (2 * t + 1))]
  wram_call (shiftLoop_spec (arrBase := au + (2 * t + 1)) (upper := m) (count := m - slot))
    with x₅ ⟨hb₅, hmem₅, hreg₅⟩
  case hbdd => wram_bounded <;> fits
  simp only [Data.set_mem] at hmem₅
  wram_exec * [splitChildPre3, (by omega : au + (2 * t + 1) + t + t - 1 = au + 4 * t)]
  wram_call (shiftLoop_spec (arrBase := au + 4 * t) (upper := m + 1) (count := m - slot))
    with x₇ ⟨-, hmem₇, hreg₇⟩
  case hbdd => wram_bounded <;> fits
  simp only [Data.set_mem] at hmem₇
  have hx₇_c : ∀ o, 2 ≤ o → o < 6 * t → x₇.mem (ac + o) = x.mem (ac + o) := fun o hlo hhi => by
    rw [hmem₇, shiftArrRight_outside _ _ _ _ (by omega) _ (by omega),
      hmem₅, shiftArrRight_outside _ _ _ _ (by omega) _ (by omega),
      hmem₃, shiftArrRight_outside _ _ _ _ (by omega) _ (by omega),
      hmem₁]
    exact memCopyUpper_at_c hsep_cz o hlo hhi x.mem
  have hk_med : x₇.mem (ac + 2 + (t - 1)) = keyAt base t x.mem c (t - 1) := by
    simpa only [keyAt, Nat.add_assoc] using hx₇_c (2 + (t - 1)) (by omega) (by omega)
  have hv_med : x₇.mem (ac + (2 * t + 1) + (t - 1)) = valAt base t x.mem c (t - 1) := by
    simpa only [valAt, Nat.add_assoc] using hx₇_c (2 * t + 1 + (t - 1)) (by omega) (by omega)
  wram_exec * [splitChildPost, hna_c, hna_u, hk_med, hv_med,
    (by omega : ac + 1 + 1 + (t - 1) = ac + 2 + (t - 1)),
    (by omega : au + 1 + 1 = au + 2),
    (by omega : ac + t + t + 1 = ac + (2 * t + 1)),
    (by omega : au + t + t + 1 = au + (2 * t + 1)),
    (by omega : au + t + t + t + t = au + 4 * t),
    (by omega : au + 4 * t + slot + 1 = au + 4 * t + (slot + 1))]
  refine fun hb => ⟨by omega, hb, mem_and_modifies
    (by wram_simp [hmem₇, hmem₅, hmem₃, hmem₁]; rfl)
    (fun a ha => memSplitChild_outside ht hm_le hslot x.mem a
      (fun h => ha <| by simp only [Block.mem_footprint, Block.Owns, arenaWords]; omega)
      (outside_node_of_not_mem_arena (by omega) ha)
      (outside_node_of_not_mem_arena (by omega) ha)
      (outside_node_of_not_mem_arena (by omega) ha))
    (by wram_simp *)⟩

private theorem keyAt_memSplitChild_eq_shift {base t u m slot c cnt i : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ t) (hm_le : m ≤ 2 * t - 2) (hslot : slot ≤ m)
    (huc : u ≠ c) (huz : u ≠ cnt) (hi : i < m + 1) (hne : i ≠ slot) :
    keyAt base t (memSplitChild base t u m slot c cnt mem) u i =
      shiftArrRight (nodeAddr base t u + 2) m (m - slot) (memCopyUpper base t c cnt mem)
        (nodeAddr base t u + 2 + i) := by
  have hb_k := base_lt_nodeAddr base t u (2 + i)
  have hst : nodeStride t = 6 * t := rfl
  dsimp only [keyAt, memSplitChild]
  iterate 5 rw [Function.update_of_ne (by omega)]
  rw [shiftArrRight_outside _ _ _ _ (by omega) _ (by omega),
    shiftArrRight_outside _ _ _ _ (by omega) _ (by omega)]

/-- Parent keys strictly before `slot` are unchanged by `memSplitChild`. -/
theorem keyAt_memSplitChild_lt {base t u m slot c cnt i : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ t) (hm_le : m ≤ 2 * t - 2) (hslot : slot ≤ m)
    (huc : u ≠ c) (huz : u ≠ cnt) (hi : i < slot) :
    keyAt base t (memSplitChild base t u m slot c cnt mem) u i = keyAt base t mem u i := by
  have hsu := nodeAddr_sep base t huc
  have hsz := nodeAddr_sep base t huz
  rw [keyAt_memSplitChild_eq_shift ht hm_le hslot huc huz (by omega) (by omega),
    shiftArrRight_outside _ _ _ _ (by omega) _ (by omega)]
  exact memCopyUpper_outside ht mem _ (by simp only [nodeStride] at hsu ⊢; omega)
    (by simp only [nodeStride] at hsz ⊢; omega)

/-- Parent keys strictly after `slot` shift right by `1` under `memSplitChild`. -/
theorem keyAt_memSplitChild_gt {base t u m slot c cnt i : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ t) (hm_le : m ≤ 2 * t - 2) (hslot : slot ≤ m)
    (huc : u ≠ c) (huz : u ≠ cnt) (hge : slot + 1 ≤ i) (hi : i < m + 1) :
    keyAt base t (memSplitChild base t u m slot c cnt mem) u i = keyAt base t mem u (i - 1) := by
  have hsu := nodeAddr_sep base t huc
  have hsz := nodeAddr_sep base t huz
  rw [keyAt_memSplitChild_eq_shift ht hm_le hslot huc huz hi (by omega),
    shiftArrRight_shifted _ m (m - slot) _ (by omega) i (by omega) (by omega)]
  exact memCopyUpper_outside ht mem _ (by simp only [nodeStride] at hsu ⊢; omega)
    (by simp only [nodeStride] at hsz ⊢; omega)

theorem not_readsWidth_splitChildCode : ¬splitChildCode.ReadsWidth := by
  simp [splitChildCode, splitChildShifts, splitChildPre1, splitChildPre2, splitChildPre3,
    splitChildPost, Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_readsWidth_copyUpperCode,
    not_readsWidth_shiftLoop]

theorem isRandFree_splitChildCode : splitChildCode.IsRandFree := by
  simp [splitChildCode, splitChildShifts, splitChildPre1, splitChildPre2, splitChildPre3,
    splitChildPost, Code.IsRandFree, isRandFree_copyUpperCode, isRandFree_shiftLoop]

end Cslib.DataStructure.BTree.WordRAM
