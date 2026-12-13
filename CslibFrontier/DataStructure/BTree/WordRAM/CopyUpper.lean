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
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Upper-Half Node Copy Subprogram (`copyUpperCode`)

Internal Word-RAM subroutine shared privately by `SplitRoot` and `SplitChild` (never re-exported
publicly by `CslibFrontier.DataStructure.BTree.WordRAM`): moves the upper `t - 1` keys/values (and
upper `t` child pointers when internal) of a full `(2 * t - 1)`-key node `c` into a fresh sibling
node `z` (`memCopyUpper`).
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

private def copyUpperPre1 : Code .standard 20 := ram[
  rSrc ← rChild * rStride;
  rSrc ← rBase + rSrc;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rDeg;
  rDst ← rCnt * rStride;
  rDst ← rBase + rDst;
  rDst ← rDst + rOne;
  rDst ← rDst + rOne;
  rDst ← rDst + rOne;
  rDst ← rDst + rOne;
  rLim ← rDeg - rOne ]

private def copyUpperPre2 : Code .standard 20 := ram[
  rSrc ← rSrc + rLim;
  rSrc ← rSrc + rDeg;
  rDst ← rDst + rLim;
  rDst ← rDst + rDeg ]

private def copyUpperBranch : Code .standard 20 := ram[
  rTmp1 ← rChild * rStride;
  rTmp1 ← rBase + rTmp1;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rOne;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rSrc ← rSrc + rLim;
    rSrc ← rSrc + rDeg;
    rDst ← rDst + rLim;
    rDst ← rDst + rDeg;
    rLim ← rDeg;
    ⟪copyArrayCode⟫
  ] else [
    rZero ← #0
  ] ]

private def copyUpperPost : Code .standard 20 := ram[
  rSrc ← rChild * rStride;
  rSrc ← rBase + rSrc;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rTmp2 ← *rSrc;
  rDst ← rCnt * rStride;
  rDst ← rBase + rDst;
  rDst ← rDst + rOne;
  rDst ← rDst + rOne;
  *rDst ← rTmp2;
  rLim ← rDeg - rOne;
  rTmp1 ← rDst + rOne;
  *rTmp1 ← rLim;
  rTmp1 ← rSrc + rOne;
  *rTmp1 ← rLim ]

/-- Copy the upper half of full node `rChild` into newly allocated sibling `rCnt` (`memCopyUpper`).
-/
def copyUpperCode : Code .standard 20 := ram[
  ⟪copyUpperPre1⟫;
  ⟪copyArrayCode⟫;
  ⟪copyUpperPre2⟫;
  ⟪copyArrayCode⟫;
  ⟪copyUpperBranch⟫;
  ⟪copyUpperPost⟫ ]

/-- Specification of `copyUpperCode`, realizing `memCopyUpper base t c z` in `21 * t + 48`
instructions. -/
theorem copyUpperCode_spec {w base capNodes t c z : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hc_cap : c < capNodes) (hz_cap : z < capNodes) (hcz : c ≠ z)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz0 : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t)
    (hchild : x.regs rChild = c) (hcnt : x.regs rCnt = z) :
    ∃ y, ExecWithin w copyUpperCode x y (21 * t + 48) ∧
      y.Bounded w ∧
      y.mem = memCopyUpper base t c z x.mem ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint x.mem y.mem ∧
      y.regs rZero = 0 ∧
      ∀ reg : Fin 20,
        reg ∉ ([rSrc, rDst, rLim, rIdx, rTmp1, rTmp2, rZero] : List (Fin 20)) →
          y.regs reg = x.regs reg := by
  have hac_le := nodeAddr_add_le_arena (base := base) hc_cap (o := 6 * t) le_rfl
  have haz_le := nodeAddr_add_le_arena (base := base) hz_cap (o := 6 * t) le_rfl
  have hsep : nodeAddr base t c + 6 * t ≤ nodeAddr base t z ∨
      nodeAddr base t z + 6 * t ≤ nodeAddr base t c := nodeAddr_sep base t hcz
  have hna_c := nodeAddr_eq_add base t c
  have hna_z := nodeAddr_eq_add base t z
  have hv_c : nodeAddr base t c + 2 + t + (t - 1) + t =
      nodeAddr base t c + (2 * t + 1) + t := by omega
  have hv_z : nodeAddr base t z + 2 + (t - 1) + t = nodeAddr base t z + (2 * t + 1) := by omega
  have hc_c : nodeAddr base t c + (2 * t + 1) + t + (t - 1) + t =
      nodeAddr base t c + 4 * t + t := by omega
  have hc_z : nodeAddr base t z + (2 * t + 1) + (t - 1) + t = nodeAddr base t z + 4 * t := by omega
  have hpres : ∀ reg : Fin 20,
      reg ∉ ([rSrc, rDst, rLim, rIdx, rTmp1, rTmp2, rZero, rOne] : List (Fin 20)) →
        copyUpperCode.Preserves reg := by
    intro reg hnot
    have hca : copyArrayCode.Preserves reg := copyArrayCode_preserves reg <| by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2⟩
    simp only [copyUpperCode, copyUpperPre1, copyUpperPre2, copyUpperBranch, copyUpperPost,
      Code.Preserves, Op.dest, Op.bin, hca, ne_eq, reduceCtorEq, not_false_eq_true,
      Option.some.injEq, and_true, true_and]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    grind
  apply WP.exists_execWithin_preserves hpres
  refine WP.bounded hbdd ?_
  wram_exec * [copyUpperCode, copyUpperPre1, hna_c, hna_z]
  wram_call (copyArrayCode_spec (srcBase := nodeAddr base t c + 2 + t)
      (dstBase := nodeAddr base t z + 2) (N := t - 1))
    with x₂ ⟨hb₂, hmem₂, hreg₂⟩
  case hbdd => wram_bounded <;> fits
  simp only [Data.set_mem] at hmem₂
  wram_exec * [copyUpperPre2, hv_c, hv_z]
  wram_call (copyArrayCode_spec (srcBase := nodeAddr base t c + (2 * t + 1) + t)
      (dstBase := nodeAddr base t z + (2 * t + 1)) (N := t - 1))
    with x₄ ⟨hb₄, hmem₄, hreg₄⟩
  case hbdd => wram_bounded <;> fits
  simp only [Data.set_mem] at hmem₄
  have hlf₄ : x₄.mem (nodeAddr base t c) = x.mem (nodeAddr base t c) := by
    rw [hmem₄, ArrayCopy.copyPrefix_outside (by omega), hmem₂,
      ArrayCopy.copyPrefix_outside (by omega)]
  apply WP.seq
  refine WP.cut (fun x₅ T₅ => T₅ ≤ 7 * t + 16 ∧ x₅.mem =
      (if x.mem (nodeAddr base t c) = 0 then
        ArrayCopy.copyPrefix x₄.mem (nodeAddr base t c + 4 * t + t) (nodeAddr base t z + 4 * t) t
      else x₄.mem) ∧
      x₅.regs rZero = 0 ∧ x₅.regs rOne = 1 ∧ x₅.regs rBase = base ∧ x₅.regs rDeg = t ∧
      x₅.regs rStride = 6 * t ∧ x₅.regs rChild = c ∧ x₅.regs rCnt = z) ?_ ?_
  · wram_exec * [copyUpperBranch, hna_c, hlf₄, hc_c, hc_z]
    · wram_call (copyArrayCode_spec (srcBase := nodeAddr base t c + 4 * t + t)
          (dstBase := nodeAddr base t z + 4 * t) (N := t))
        with x₅ ⟨-, hmem₅, hreg₅⟩
      case hbdd => wram_bounded <;> fits
      exact ⟨by omega, by simp only [hmem₅, Data.set_mem, hc, ↓reduceIte], by regs_frame⟩
    · exact ⟨by simp only [Data.set_mem, hc, ↓reduceIte], by regs_frame⟩
  · rintro x₅ T₅ ⟨hT₅, hmem₅, hz₅, ho₅, hb₅, hd₅, hst₅, hch₅, hcnt₅⟩
    have hlf₅ : x₅.mem (nodeAddr base t c) = x.mem (nodeAddr base t c) := by
      rw [hmem₅]
      split_ifs
      exacts [(ArrayCopy.copyPrefix_outside (by omega)).trans hlf₄, hlf₄]
    wram_exec * [copyUpperPost, hna_c, hna_z, hlf₅]
    refine fun hb => ⟨by omega, fun hkeep => ⟨hb, mem_and_modifies
      (by dsimp only [memCopyUpper]; wram_simp [hmem₅, hmem₄, hmem₂])
      (fun a ha => memCopyUpper_outside ht x.mem a
        (outside_node_of_not_mem_arena hc_cap ha) (outside_node_of_not_mem_arena hz_cap ha))
      ⟨by wram_simp [hz₅], fun reg hnot => ?_⟩⟩⟩
    by_cases hr1 : reg = rOne
    · subst hr1; wram_simp [ho₅, ho]
    · refine hkeep reg ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1,
        hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2, hr1⟩

/-- `memCopyUpper` leaves every key, value, and child cell (`2 ≤ o < 6 * t`) of `c` unchanged when
`nodeAddr c + 6 * t ≤ nodeAddr cnt`. -/
theorem memCopyUpper_at_c {base t c cnt : ℕ}
    (hsep : nodeAddr base t c + 6 * t ≤ nodeAddr base t cnt)
    (o : ℕ) (ho_lo : 2 ≤ o) (ho_hi : o < 6 * t) (mem : ℕ → ℕ) :
    memCopyUpper base t c cnt mem (nodeAddr base t c + o) = mem (nodeAddr base t c + o) := by
  dsimp only [memCopyUpper]
  generalize nodeAddr base t c = ac, nodeAddr base t cnt = az at hsep ⊢
  iterate 3 rw [Function.update_of_ne (by omega)]
  split_ifs <;> repeat rw [ArrayCopy.copyPrefix_outside (by omega)]

theorem not_readsWidth_copyUpperCode : ¬copyUpperCode.ReadsWidth := by
  simp [copyUpperCode, copyUpperPre1, copyUpperPre2, copyUpperBranch, copyUpperPost,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_readsWidth_copyArrayCode]

theorem isRandFree_copyUpperCode : copyUpperCode.IsRandFree := by
  simp [copyUpperCode, copyUpperPre1, copyUpperPre2, copyUpperBranch, copyUpperPost,
    Code.IsRandFree, isRandFree_copyArrayCode]

end Cslib.DataStructure.BTree.WordRAM
