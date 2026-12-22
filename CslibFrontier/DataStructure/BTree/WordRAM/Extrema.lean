/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.DataStructure.BTree.WordRAM.Rep
import CslibFrontier.DataStructure.BTree.WordRAM.Loops
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.NatFarkas

/-!
# Word-RAM B-Tree Minimum and Maximum

`minCode` and `maxCode` find the least and the greatest entry of the arena-allocated B-tree of
`CslibFrontier.DataStructure.BTree.WordRAM.Rep` over `Cslib.WordRAM.Basis.standard`. Each walks
one root-to-leaf path, along first children or along last children, compares no keys, and leaves
memory unchanged. The result is returned in `rFound`, `rKey` and `rVal`.

## Main definitions

* `Cslib.DataStructure.BTree.WordRAM.minCode`, `Cslib.DataStructure.BTree.WordRAM.maxCode`:
  structured code for `BTree.min?` and `BTree.max?`.
* `Cslib.DataStructure.BTree.WordRAM.minProgram`, `Cslib.DataStructure.BTree.WordRAM.maxProgram`:
  halting flat programs, which halt with `rFound`.

## Main results

* `Cslib.DataStructure.BTree.WordRAM.minCode_spec`: `minCode` computes `BTree.min? tr` in at most
  `13 * tr.height + 25` instructions.
* `Cslib.DataStructure.BTree.WordRAM.maxCode_spec`: `maxCode` computes `BTree.max? tr` in at most
  `16 * tr.height + 25` instructions.
* `Cslib.DataStructure.BTree.WordRAM.minCode_log_spec`,
  `Cslib.DataStructure.BTree.WordRAM.maxCode_log_spec`: the same bounds with
  `Nat.log t ((tr.size + 1) / 2) + 1` in place of the height.
* `Cslib.DataStructure.BTree.WordRAM.minProgram_spec`,
  `Cslib.DataStructure.BTree.WordRAM.maxProgram_spec`: halting specifications of the flat
  programs.

The bounds do not depend on the minimum degree `t`, since no node is scanned.
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

/-- The leftmost leaf of a subtree is one of its nodes. -/
theorem leftmostLeaf_mem_readNodeSet (l base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) :
    leftmostLeaf l base t mem u ∈ readNodeSet l base t mem u := by
  induction l generalizing u with
  | zero => exact self_mem_readNodeSet 0 base t mem u
  | succ l ih =>
    exact child_subset_readNodeSet l base t mem u 0 (Nat.succ_pos _) (ih _)

/-- The rightmost leaf of a subtree is one of its nodes. -/
theorem rightmostLeaf_mem_readNodeSet (l base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) :
    rightmostLeaf l base t mem u ∈ readNodeSet l base t mem u := by
  induction l generalizing u with
  | zero => exact self_mem_readNodeSet 0 base t mem u
  | succ l ih =>
    exact child_subset_readNodeSet l base t mem u _ (Nat.lt_succ_self _) (ih _)

/-- The rightmost leaf of a valid subtree is a valid leaf. -/
theorem ValidNode.rightmostLeaf {l base t : ℕ} {mem : ℕ → ℕ} {u : ℕ}
    (hv : ValidNode l base t mem u) :
    ValidNode 0 base t mem (rightmostLeaf l base t mem u) := by
  induction l generalizing u with
  | zero => exact hv
  | succ l ih => exact ih (hv.child_valid (Nat.lt_succ_self _))

/-- Compute `rSrc = nodeAddr rCur`, then move `rCur` to the first child of an interior node or
clear `rActive` at a leaf. -/
private def minStep : Code .standard 20 := ram[
  rSrc ← rCur * rStride;
  rSrc ← rBase + rSrc;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rTmp2 ← *rSrc;
  if rTmp2 = rZero then [
    rTmp1 ← rSrc + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rCur ← *rTmp1
  ] else [
    rActive ← #0
  ] ]

private theorem minStep_spec {w base capNodes t u : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hcur : x.regs rCur = u) :
    ∃ y, ExecWithin w minStep x y 11 ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rBase = base ∧
      y.regs rDeg = t ∧ y.regs rStride = 6 * t ∧
      y.regs rSrc = nodeAddr base t u ∧
      (if leafFlag base t x.mem u = 0 then
        y.regs rCur = childAt base t x.mem u 0 ∧ y.regs rActive = x.regs rActive
      else y.regs rActive = 0) := by
  have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hna := nodeAddr_eq_add base t u
  set au := nodeAddr base t u
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  wram_exec * (disch := nat_farkas_disch) [minStep, hna,
    id (by nat_farkas : au + t + t + t + t = au + 4 * t)]
  all_goals refine fun hb => ⟨by nat_farkas, hb, rfl, ?_⟩
  all_goals wram_simp * (disch := nat_farkas_disch) [leafFlag, childAt, hc, au]

private def minLoop : Code .standard 20 := ram[
  while rZero < rActive do [⟪minStep⟫] ]

private theorem minLoop_spec {l w base capNodes t u : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hv : ValidNode l base t x.mem u)
    (hcap : readNodeSet l base t x.mem u ⊆ Finset.range capNodes)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hcur : x.regs rCur = u)
    (hact : x.regs rActive = 1) :
    ∃ y, ExecWithin w minLoop x y (13 * (l + 1) + 2) ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs rOne = 1 ∧ y.regs rBase = base ∧ y.regs rDeg = t ∧
      y.regs rSrc = nodeAddr base t (leftmostLeaf l base t x.mem u) := by
  induction l generalizing u x with
  | zero =>
    have hu_cap : u < capNodes :=
      Finset.mem_range.mp (hcap (self_mem_readNodeSet 0 base t x.mem u))
    obtain ⟨x₁, hstep, hb₁, hmem₁, hz₁, ho₁, hbase₁, hd₁, -, hsrc₁, hbr⟩ :=
      minStep_spec ht hu_cap hbdd hfit hz ho hbase hdeg hstride hcur
    simp only [hv.leafFlag_eq, Nat.one_ne_zero, ↓reduceIte] at hbr
    exact ⟨x₁, (hstep.loop_iter (by simp only [Cond.holds_lt, hz, hact, Nat.zero_lt_one])
      (ExecWithin.loop_exit (by simp only [Cond.holds_lt, hz₁, hbr, Nat.lt_irrefl,
        not_false_eq_true]))).mono (by nat_farkas), hb₁, hmem₁, ho₁, hbase₁, hd₁, hsrc₁⟩
  | succ l ih =>
    have hu_cap : u < capNodes :=
      Finset.mem_range.mp (hcap (self_mem_readNodeSet (l + 1) base t x.mem u))
    obtain ⟨x₁, hstep, hb₁, hmem₁, hz₁, ho₁, hbase₁, hd₁, hst₁, -, hbr⟩ :=
      minStep_spec ht hu_cap hbdd hfit hz ho hbase hdeg hstride hcur
    simp only [hv.leafFlag_eq, Nat.succ_ne_zero, ↓reduceIte] at hbr
    obtain ⟨hcur₁, hact₁⟩ := hbr
    obtain ⟨y, hy, hby, hmemy, hoy, hbasey, hdy, hsrcy⟩ :=
      ih hb₁ (hmem₁ ▸ hv.child_valid (Nat.succ_pos _))
        (hmem₁ ▸ (child_subset_readNodeSet l base t x.mem u 0 (Nat.succ_pos _)).trans hcap)
        hz₁ ho₁ hbase₁ hd₁ hst₁ hcur₁ (hact₁.trans hact)
    rw [hmem₁] at hsrcy
    exact ⟨y, (hstep.loop_iter (by simp only [Cond.holds_lt, hz, hact, Nat.zero_lt_one])
      hy).mono (by nat_farkas), hby, hmemy.trans hmem₁, hoy, hbasey, hdy, hsrcy⟩

/-- Find the least entry of the arena at `rBase` of minimum degree `rDeg`, setting `rFound`
(`1`, or `0` for the empty tree), `rKey` and `rVal` (the entry, or `0`) without modifying
memory. -/
def minCode : Code .standard 20 := ram[
  rZero ← #0;
  rOne ← #1;
  rFound ← #0;
  rKey ← #0;
  rVal ← #0;
  rTmp1 ← rBase + rOne;
  rCnt ← *rTmp1;
  if rCnt = rZero then [
    rZero ← #0
  ] else [
    rStride ← rDeg + rDeg;
    rTmp1 ← rStride + rStride;
    rStride ← rStride + rTmp1;
    rCur ← *rBase;
    rActive ← #1;
    ⟪minLoop⟫;
    rTmp1 ← rSrc + rOne;
    rTmp1 ← rTmp1 + rOne;
    rKey ← *rTmp1;
    rTmp1 ← rSrc + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rOne;
    rVal ← *rTmp1;
    rFound ← #1
  ] ]

/-- `minCode` evaluates `BTree.min? tr` in at most `13 * tr.height + 25` standard Word-RAM
instructions without modifying memory, preserving `Rep`. -/
theorem minCode_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y, ExecWithin w minCode x y (13 * tr.height + 25) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.min? tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.min? tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.min? tr).map Prod.snd).getD 0 := by
  have ⟨hbdd, ht, hbase, hdeg, hfit, hcnt_le, hspec⟩ := hr
  have h2 : 2 ≤ arenaWords t capNodes := Nat.le_add_right 2 _
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  rcases hspec with ⟨hcnt0, rfl⟩ | ⟨hcnt_pos, l, rfl, hv, hs, hrange⟩
  · wram_exec * (disch := nat_farkas_disch) [minCode, hcnt0]
    exact fun hb => ⟨by nat_farkas,
      ⟨hb, ht, by regs_frame, by regs_frame, hfit, hcnt_le, Or.inl ⟨hcnt0, rfl⟩⟩,
      rfl, by wram_simp (disch := nat_farkas_disch) [BTree.min?_leaf]; rfl,
      by wram_simp (disch := nat_farkas_disch) [BTree.min?_leaf]; rfl,
      by wram_simp (disch := nat_farkas_disch) [BTree.min?_leaf]; rfl⟩
  · have hst_le := stride_le_arena (base := base) (t := t) (by nat_farkas : 1 ≤ capNodes)
    have hcap_sub : readNodeSet l base t x.mem (x.mem base) ⊆ Finset.range capNodes :=
      hrange.trans (Finset.range_mono hcnt_le)
    wram_exec * (disch := nat_farkas_disch) [minCode,
      id (by nat_farkas : x.mem (base + 1) ≠ 0),
      id (by nat_farkas : t + t + (t + t + (t + t)) = 6 * t)]
    wram_call (minLoop_spec (l := l) (base := base) (capNodes := capNodes) (t := t)
        (u := x.mem base) ht) with y ⟨hby, hmem_y, ho_y, hb_y, hd_y, hsrc_y⟩
    case hbdd =>
      have := hbdd.2 (base + 1)
      have := hbdd.2 base
      wram_bounded <;> nat_farkas
    simp only [Data.set_mem] at hmem_y hsrc_y
    have hu'_cap : leftmostLeaf l base t x.mem (x.mem base) < capNodes :=
      Finset.mem_range.mp (hcap_sub (leftmostLeaf_mem_readNodeSet ..))
    have ha_le := nodeAddr_add_le_arena (base := base) hu'_cap (o := 6 * t) le_rfl
    rw [min?_readTree hv, hv.balanced_and_height.2]
    set au := nodeAddr base t (leftmostLeaf l base t x.mem (x.mem base))
    wram_exec * (disch := nat_farkas_disch) [hmem_y,
      id (by nat_farkas : au + 1 + 1 = au + 2),
      id (by nat_farkas : au + t + t + 1 = au + (2 * t + 1))]
    refine fun hb => ⟨by nat_farkas,
      ⟨hb, ht, ?_, ?_, hfit, ?_, ?_⟩, hmem_y, ?_, ?_, ?_⟩
    · wram_simp (disch := nat_farkas_disch) [hb_y]
    · wram_simp (disch := nat_farkas_disch) [hd_y]
    · simpa only [Data.set_mem, hmem_y] using hcnt_le
    · simp only [Data.set_mem, hmem_y]
      exact Or.inr ⟨hcnt_pos, l, rfl, hv, hs, hrange⟩
    · wram_simp (disch := nat_farkas_disch)
      rfl
    · wram_simp (disch := nat_farkas_disch) [keyAt, au]
      rfl
    · wram_simp (disch := nat_farkas_disch) [valAt, au]
      rfl

/-- Logarithmic Word-RAM instruction bound for `minCode`. -/
theorem minCode_log_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y, ExecWithin w minCode x y (13 * (Nat.log t ((tr.size + 1) / 2) + 1) + 25) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.min? tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.min? tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.min? tr).map Prod.snd).getD 0 := by
  obtain ⟨y, he, hrep, hmem, hfnd, hkey, hval⟩ := minCode_spec hr
  have hle := Nat.mul_le_mul_left 13 hr.height_le_log
  exact ⟨y, he.mono (by nat_farkas), hrep, hmem, hfnd, hkey, hval⟩

/-- Complete flat Word-RAM program for the least entry (`minCode` followed by `halt rFound`). -/
def minProgram : Program .standard 20 := minCode.program rFound

/-- `minCode` does not read the runtime word width `w`. -/
theorem not_readsWidth_minCode : ¬minCode.ReadsWidth := by
  simp [minCode, minLoop, minStep, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- `minCode` is deterministic (`rand`-free). -/
theorem isRandFree_minCode : minCode.IsRandFree := by
  simp [minCode, minLoop, minStep, Code.IsRandFree]

/-- `minProgram` does not read the runtime word width `w`. -/
theorem not_readsWidth_minProgram : ¬minProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_minCode rFound

/-- `minProgram` is deterministic (`rand`-free). -/
theorem isRandFree_minProgram : minProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_minCode

/-- Halting flat-program specification of `minProgram`: at most
`13 * (Nat.log t ((tr.size + 1) / 2) + 1) + 26` Word-RAM instructions, charging the final `halt`.
It halts with `1` if the tree has an entry and `0` otherwise, with the least entry in `rKey` and
`rVal`, memory unchanged and `Rep` preserved. -/
theorem minProgram_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y steps,
      Runs w minProgram ⟨0, x⟩ ⟨minCode.size, y⟩ steps ∧
      step w minProgram ⟨minCode.size, y⟩ =
        .halt (if (BTree.min? tr).isSome then 1 else 0) ∧
      steps + 1 ≤ 13 * (Nat.log t ((tr.size + 1) / 2) + 1) + 26 ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rKey = ((BTree.min? tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.min? tr).map Prod.snd).getD 0 := by
  obtain ⟨y, ⟨steps, hle, hexec⟩, hrep, hmem, hfnd, hkey, hval⟩ := minCode_log_spec hr
  have hhalt : step w minProgram ⟨0 + minCode.size, y⟩ = .halt (y.regs rFound) :=
    step_halt (by simp [minProgram, Code.program])
  rw [Nat.zero_add, hfnd] at hhalt
  have hruns : Runs w minProgram ⟨0, x⟩ ⟨minCode.size, y⟩ steps := by
    simpa only [Nat.zero_add] using
      hexec.runs (pc := 0) (p := minProgram) (Program.Contains.self _).append_left
  exact ⟨y, steps, hruns, hhalt, by nat_farkas, hrep, hmem, hkey, hval⟩

/-- Compute `rSrc = nodeAddr rCur` and `rNumK = numKeys rCur`, then move `rCur` to the last child
of an interior node or clear `rActive` at a leaf. -/
private def maxStep : Code .standard 20 := ram[
  rSrc ← rCur * rStride;
  rSrc ← rBase + rSrc;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rTmp1 ← rSrc + rOne;
  rNumK ← *rTmp1;
  rTmp2 ← *rSrc;
  if rTmp2 = rZero then [
    rTmp1 ← rSrc + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rNumK;
    rCur ← *rTmp1
  ] else [
    rActive ← #0
  ] ]

private theorem maxStep_spec {w base capNodes t u : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hm_le : numKeys base t x.mem u ≤ 2 * t - 1)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hcur : x.regs rCur = u) :
    ∃ y, ExecWithin w maxStep x y 14 ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rBase = base ∧
      y.regs rDeg = t ∧ y.regs rStride = 6 * t ∧
      y.regs rSrc = nodeAddr base t u ∧ y.regs rNumK = numKeys base t x.mem u ∧
      (if leafFlag base t x.mem u = 0 then
        y.regs rCur = childAt base t x.mem u (numKeys base t x.mem u) ∧
          y.regs rActive = x.regs rActive
      else y.regs rActive = 0) := by
  have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hna := nodeAddr_eq_add base t u
  have hnk : x.mem (nodeAddr base t u + 1) = numKeys base t x.mem u := rfl
  set au := nodeAddr base t u
  set m := numKeys base t x.mem u
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  wram_exec * (disch := nat_farkas_disch) [maxStep, hna, hnk,
    id (by nat_farkas : au + t + t + t + t = au + 4 * t)]
  all_goals refine fun hb => ⟨by nat_farkas, hb, rfl, ?_⟩
  all_goals wram_simp * (disch := nat_farkas_disch) [leafFlag, childAt, hc, au]

private def maxLoop : Code .standard 20 := ram[
  while rZero < rActive do [⟪maxStep⟫] ]

private theorem maxLoop_spec {l w base capNodes t u : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hv : ValidNode l base t x.mem u)
    (hcap : readNodeSet l base t x.mem u ⊆ Finset.range capNodes)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hcur : x.regs rCur = u)
    (hact : x.regs rActive = 1) :
    ∃ y, ExecWithin w maxLoop x y (16 * (l + 1) + 2) ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs rOne = 1 ∧ y.regs rBase = base ∧ y.regs rDeg = t ∧
      y.regs rSrc = nodeAddr base t (rightmostLeaf l base t x.mem u) ∧
      y.regs rNumK = numKeys base t x.mem (rightmostLeaf l base t x.mem u) := by
  induction l generalizing u x with
  | zero =>
    have hu_cap : u < capNodes :=
      Finset.mem_range.mp (hcap (self_mem_readNodeSet 0 base t x.mem u))
    obtain ⟨x₁, hstep, hb₁, hmem₁, hz₁, ho₁, hbase₁, hd₁, -, hsrc₁, hnk₁, hbr⟩ :=
      maxStep_spec ht hu_cap hv.numKeys_le hbdd hfit hz ho hbase hdeg hstride hcur
    simp only [hv.leafFlag_eq, Nat.one_ne_zero, ↓reduceIte] at hbr
    exact ⟨x₁, (hstep.loop_iter (by simp only [Cond.holds_lt, hz, hact, Nat.zero_lt_one])
      (ExecWithin.loop_exit (by simp only [Cond.holds_lt, hz₁, hbr, Nat.lt_irrefl,
        not_false_eq_true]))).mono (by nat_farkas), hb₁, hmem₁, ho₁, hbase₁, hd₁, hsrc₁, hnk₁⟩
  | succ l ih =>
    have hu_cap : u < capNodes :=
      Finset.mem_range.mp (hcap (self_mem_readNodeSet (l + 1) base t x.mem u))
    obtain ⟨x₁, hstep, hb₁, hmem₁, hz₁, ho₁, hbase₁, hd₁, hst₁, -, -, hbr⟩ :=
      maxStep_spec ht hu_cap hv.numKeys_le hbdd hfit hz ho hbase hdeg hstride hcur
    simp only [hv.leafFlag_eq, Nat.succ_ne_zero, ↓reduceIte] at hbr
    obtain ⟨hcur₁, hact₁⟩ := hbr
    obtain ⟨y, hy, hby, hmemy, hoy, hbasey, hdy, hsrcy, hnky⟩ :=
      ih hb₁ (hmem₁ ▸ hv.child_valid (Nat.lt_succ_self _))
        (hmem₁ ▸ (child_subset_readNodeSet l base t x.mem u _ (Nat.lt_succ_self _)).trans hcap)
        hz₁ ho₁ hbase₁ hd₁ hst₁ hcur₁ (hact₁.trans hact)
    rw [hmem₁] at hsrcy hnky
    exact ⟨y, (hstep.loop_iter (by simp only [Cond.holds_lt, hz, hact, Nat.zero_lt_one])
      hy).mono (by nat_farkas), hby, hmemy.trans hmem₁, hoy, hbasey, hdy, hsrcy, hnky⟩

/-- Find the greatest entry of the arena at `rBase` of minimum degree `rDeg`, setting `rFound`
(`1`, or `0` for the empty tree), `rKey` and `rVal` (the entry, or `0`) without modifying
memory. -/
def maxCode : Code .standard 20 := ram[
  rZero ← #0;
  rOne ← #1;
  rFound ← #0;
  rKey ← #0;
  rVal ← #0;
  rTmp1 ← rBase + rOne;
  rCnt ← *rTmp1;
  if rCnt = rZero then [
    rZero ← #0
  ] else [
    rStride ← rDeg + rDeg;
    rTmp1 ← rStride + rStride;
    rStride ← rStride + rTmp1;
    rCur ← *rBase;
    rActive ← #1;
    ⟪maxLoop⟫;
    rTmp1 ← rSrc + rOne;
    rTmp1 ← rTmp1 + rNumK;
    rKey ← *rTmp1;
    rTmp1 ← rSrc + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rNumK;
    rVal ← *rTmp1;
    rFound ← #1
  ] ]

/-- `maxCode` evaluates `BTree.max? tr` in at most `16 * tr.height + 25` standard Word-RAM
instructions without modifying memory, preserving `Rep`. -/
theorem maxCode_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y, ExecWithin w maxCode x y (16 * tr.height + 25) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.max? tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.max? tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.max? tr).map Prod.snd).getD 0 := by
  have ⟨hbdd, ht, hbase, hdeg, hfit, hcnt_le, hspec⟩ := hr
  have h2 : 2 ≤ arenaWords t capNodes := Nat.le_add_right 2 _
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  rcases hspec with ⟨hcnt0, rfl⟩ | ⟨hcnt_pos, l, rfl, hv, hs, hrange⟩
  · wram_exec * (disch := nat_farkas_disch) [maxCode, hcnt0]
    exact fun hb => ⟨by nat_farkas,
      ⟨hb, ht, by regs_frame, by regs_frame, hfit, hcnt_le, Or.inl ⟨hcnt0, rfl⟩⟩,
      rfl, by wram_simp (disch := nat_farkas_disch) [BTree.max?_leaf]; rfl,
      by wram_simp (disch := nat_farkas_disch) [BTree.max?_leaf]; rfl,
      by wram_simp (disch := nat_farkas_disch) [BTree.max?_leaf]; rfl⟩
  · have hst_le := stride_le_arena (base := base) (t := t) (by nat_farkas : 1 ≤ capNodes)
    have hcap_sub : readNodeSet l base t x.mem (x.mem base) ⊆ Finset.range capNodes :=
      hrange.trans (Finset.range_mono hcnt_le)
    wram_exec * (disch := nat_farkas_disch) [maxCode,
      id (by nat_farkas : x.mem (base + 1) ≠ 0),
      id (by nat_farkas : t + t + (t + t + (t + t)) = 6 * t)]
    wram_call (maxLoop_spec (l := l) (base := base) (capNodes := capNodes) (t := t)
        (u := x.mem base) ht) with y ⟨hby, hmem_y, ho_y, hb_y, hd_y, hsrc_y, hnk_y⟩
    case hbdd =>
      have := hbdd.2 (base + 1)
      have := hbdd.2 base
      wram_bounded <;> nat_farkas
    simp only [Data.set_mem] at hmem_y hsrc_y hnk_y
    have hu'_cap : rightmostLeaf l base t x.mem (x.mem base) < capNodes :=
      Finset.mem_range.mp (hcap_sub (rightmostLeaf_mem_readNodeSet ..))
    have ha_le := nodeAddr_add_le_arena (base := base) hu'_cap (o := 6 * t) le_rfl
    have hm_pos := hv.rightmostLeaf.numKeys_pos
    have hm_le := hv.rightmostLeaf.numKeys_le
    rw [max?_readTree hv, hv.balanced_and_height.2]
    set au := nodeAddr base t (rightmostLeaf l base t x.mem (x.mem base))
    set m := numKeys base t x.mem (rightmostLeaf l base t x.mem (x.mem base))
    wram_exec * (disch := nat_farkas_disch) [hmem_y,
      id (by omega : au + 1 + m = au + 2 + (m - 1)),
      id (by omega : au + t + t + m = au + (2 * t + 1) + (m - 1))]
    refine fun hb => ⟨by nat_farkas,
      ⟨hb, ht, ?_, ?_, hfit, ?_, ?_⟩, hmem_y, ?_, ?_, ?_⟩
    · wram_simp (disch := nat_farkas_disch) [hb_y]
    · wram_simp (disch := nat_farkas_disch) [hd_y]
    · simpa only [Data.set_mem, hmem_y] using hcnt_le
    · simp only [Data.set_mem, hmem_y]
      exact Or.inr ⟨hcnt_pos, l, rfl, hv, hs, hrange⟩
    · wram_simp (disch := nat_farkas_disch)
      rfl
    · wram_simp (disch := nat_farkas_disch) [keyAt, au]
      rfl
    · wram_simp (disch := nat_farkas_disch) [valAt, au]
      rfl

/-- Logarithmic Word-RAM instruction bound for `maxCode`. -/
theorem maxCode_log_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y, ExecWithin w maxCode x y (16 * (Nat.log t ((tr.size + 1) / 2) + 1) + 25) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.max? tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.max? tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.max? tr).map Prod.snd).getD 0 := by
  obtain ⟨y, he, hrep, hmem, hfnd, hkey, hval⟩ := maxCode_spec hr
  have hle := Nat.mul_le_mul_left 16 hr.height_le_log
  exact ⟨y, he.mono (by nat_farkas), hrep, hmem, hfnd, hkey, hval⟩

/-- Complete flat Word-RAM program for the greatest entry (`maxCode` followed by `halt rFound`). -/
def maxProgram : Program .standard 20 := maxCode.program rFound

/-- `maxCode` does not read the runtime word width `w`. -/
theorem not_readsWidth_maxCode : ¬maxCode.ReadsWidth := by
  simp [maxCode, maxLoop, maxStep, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- `maxCode` is deterministic (`rand`-free). -/
theorem isRandFree_maxCode : maxCode.IsRandFree := by
  simp [maxCode, maxLoop, maxStep, Code.IsRandFree]

/-- `maxProgram` does not read the runtime word width `w`. -/
theorem not_readsWidth_maxProgram : ¬maxProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_maxCode rFound

/-- `maxProgram` is deterministic (`rand`-free). -/
theorem isRandFree_maxProgram : maxProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_maxCode

/-- Halting flat-program specification of `maxProgram`: at most
`16 * (Nat.log t ((tr.size + 1) / 2) + 1) + 26` Word-RAM instructions, charging the final `halt`.
It halts with `1` if the tree has an entry and `0` otherwise, with the greatest entry in `rKey` and
`rVal`, memory unchanged and `Rep` preserved. -/
theorem maxProgram_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y steps,
      Runs w maxProgram ⟨0, x⟩ ⟨maxCode.size, y⟩ steps ∧
      step w maxProgram ⟨maxCode.size, y⟩ =
        .halt (if (BTree.max? tr).isSome then 1 else 0) ∧
      steps + 1 ≤ 16 * (Nat.log t ((tr.size + 1) / 2) + 1) + 26 ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rKey = ((BTree.max? tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.max? tr).map Prod.snd).getD 0 := by
  obtain ⟨y, ⟨steps, hle, hexec⟩, hrep, hmem, hfnd, hkey, hval⟩ := maxCode_log_spec hr
  have hhalt : step w maxProgram ⟨0 + maxCode.size, y⟩ = .halt (y.regs rFound) :=
    step_halt (by simp [maxProgram, Code.program])
  rw [Nat.zero_add, hfnd] at hhalt
  have hruns : Runs w maxProgram ⟨0, x⟩ ⟨maxCode.size, y⟩ steps := by
    simpa only [Nat.zero_add] using
      hexec.runs (pc := 0) (p := maxProgram) (Program.Contains.self _).append_left
  exact ⟨y, steps, hruns, hhalt, by nat_farkas, hrep, hmem, hkey, hval⟩

end Cslib.DataStructure.BTree.WordRAM
