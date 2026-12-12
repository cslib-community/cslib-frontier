/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.DataStructure.BTree.WordRAM.Rep
import CslibFrontier.DataStructure.BTree.WordRAM.Loops
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Word-RAM B-Tree Lookup (`O(t log_t n)`)

Root-to-leaf B-tree lookup code `lookupCode` and complete halting flat program `lookupProgram` over
`Cslib.WordRAM.Basis.standard` (`20` registers), computing `BTree.lookup k tr` in at most
`(16 * t + 21) * tr.height + 16` (`O(t log_t n)`) instructions without modifying memory while
preserving `Rep`.

## Main definitions

* `Cslib.DataStructure.BTree.WordRAM.lookupCode`: structured B-tree lookup code over
  `Basis.standard`.
* `Cslib.DataStructure.BTree.WordRAM.lookupProgram`: halting flat program
  (`lookupCode.program rVal`).

## Main results

* `Cslib.DataStructure.BTree.WordRAM.lookupCode_spec`,
  `Cslib.DataStructure.BTree.WordRAM.lookupCode_log_spec`,
  `Cslib.DataStructure.BTree.WordRAM.lookupProgram_spec`: `O(t * tr.height)` and `O(t log_t n)`
  Word-RAM instruction bounds for `lookupCode` and `lookupProgram`.
* `Cslib.DataStructure.BTree.WordRAM.not_readsWidth_lookupCode`,
  `Cslib.DataStructure.BTree.WordRAM.isRandFree_lookupCode`,
  `Cslib.DataStructure.BTree.WordRAM.not_readsWidth_lookupProgram`,
  `Cslib.DataStructure.BTree.WordRAM.isRandFree_lookupProgram`: width-independence and
  determinism (`rand`-freedom) certificates.
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

private def lookupDescendOrStop : Code .standard 20 := ram[
  rTmp1 ← rSrc - rOne;
  rTmp1 ← rTmp1 - rOne;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rSlot;
    rCur ← *rTmp1
  ] else [
    rActive ← #0
  ] ]

private def lookupBranch : Code .standard 20 := ram[
  if rSlot < rNumK then [
    rTmp1 ← rSrc + rSlot;
    rTmp2 ← *rTmp1;
    if rTmp2 = rKey then [
      rFound ← #1;
      rTmp1 ← rSrc + rDeg;
      rTmp1 ← rTmp1 + rDeg;
      rTmp1 ← rTmp1 - rOne;
      rTmp1 ← rTmp1 + rSlot;
      rVal ← *rTmp1;
      rActive ← #0
    ] else [
      ⟪lookupDescendOrStop⟫
    ]
  ] else [
    ⟪lookupDescendOrStop⟫
  ] ]

private def lookupStep : Code .standard 20 := ram[
  ⟪loadAndScan⟫;
  ⟪lookupBranch⟫ ]

private def lookupLoop : Code .standard 20 := ram[
  while rZero < rActive do [⟪lookupStep⟫] ]

/-- Look up key `rKey` in the arena at `rBase` of minimum degree `rDeg`, setting `rFound` (`1` or
`0`) and `rVal` (found value or `0`) without modifying memory. -/
def lookupCode : Code .standard 20 := ram[
  rZero ← #0;
  rOne ← #1;
  rFound ← #0;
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
    ⟪lookupLoop⟫
  ] ]

private theorem lookupStep_spec {w base capNodes t u k : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hm_le : numKeys base t x.mem u ≤ 2 * t - 1)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hkey : x.regs rKey = k) (hcur : x.regs rCur = u) :
    let m := numKeys base t x.mem u
    let slot := slotCount base t x.mem u k m
    ∃ y, ExecWithin w lookupStep x y (16 * t + 19) ∧
      y.Bounded w ∧
      y.mem = x.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧
      y.regs rStride = 6 * t ∧ y.regs rKey = k ∧
      (if slot < m ∧ keyAt base t x.mem u slot = k then
        y.regs rFound = 1 ∧ y.regs rVal = valAt base t x.mem u slot ∧ y.regs rActive = 0
      else if leafFlag base t x.mem u = 0 then
        y.regs rCur = childAt base t x.mem u slot ∧ y.regs rActive = x.regs rActive ∧
          y.regs rFound = x.regs rFound ∧ y.regs rVal = x.regs rVal
      else
        y.regs rActive = 0 ∧ y.regs rFound = x.regs rFound ∧ y.regs rVal = x.regs rVal) := by
  have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  set m := numKeys base t x.mem u
  set slot := slotCount base t x.mem u k m
  have hslot_le := slotCount_le base t x.mem u k m
  have hsub2 : nodeAddr base t u + 2 - 1 - 1 = nodeAddr base t u := by omega
  have hadd4 : nodeAddr base t u + t + t + t + t = nodeAddr base t u + 4 * t := by omega
  have hv_arith : nodeAddr base t u + 2 + t + t - 1 = nodeAddr base t u + (2 * t + 1) := by omega
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  unfold lookupStep
  wram_call (loadAndScan_spec (capNodes := capNodes) ht hu_cap hm_le)
    with x₂ ⟨-, hmem₂, hz₂, ho₂, hb₂, hd₂, hst₂, hk₂, -, hsrc₂, hnk₂, hslot₂, hreg₂⟩
  have hks : x₂.mem (nodeAddr base t u + 2 + slot) = keyAt base t x.mem u slot := by
    rw [hmem₂]; rfl
  have hvs : x₂.mem (nodeAddr base t u + (2 * t + 1) + slot) = valAt base t x.mem u slot := by
    rw [hmem₂]; rfl
  have hlf : x₂.mem (nodeAddr base t u) = leafFlag base t x.mem u := by rw [hmem₂]; rfl
  have hch : x₂.mem (nodeAddr base t u + 4 * t + slot) = childAt base t x.mem u slot := by
    rw [hmem₂]; rfl
  wram_exec * [lookupBranch, lookupDescendOrStop, hsub2, hadd4, hv_arith, hks, hvs, hlf, hch]
  all_goals refine fun hb => ⟨by omega, hb, hmem₂, ?_⟩
  all_goals wram_simp *
  all_goals split_ifs <;> tauto

/-- A lookup step that clears `rActive` ends the descent loop after one iteration. -/
private theorem lookupLoop_of_stop {w t l : ℕ} {x y : Data 20}
    (hstep : ExecWithin w lookupStep x y (16 * t + 19))
    (hz : x.regs rZero = 0) (hact : x.regs rActive = 1)
    (hz_y : y.regs rZero = 0) (hact_y : y.regs rActive = 0) :
    ExecWithin w lookupLoop x y ((16 * t + 21) * (l + 1) + 2) := by
  have := Nat.le_mul_of_pos_right (16 * t + 21) (by omega : 0 < l + 1)
  exact (hstep.loop_iter (by simp only [Cond.holds_lt, hz, hact, Nat.zero_lt_one])
    (ExecWithin.loop_exit (by simp only [Cond.holds_lt, hz_y, hact_y, Nat.lt_irrefl,
      not_false_eq_true]))).mono (by omega)

private theorem lookupLoop_spec {l w base capNodes t u k : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hv : ValidNode l base t x.mem u) (hs : SortedNode l base t x.mem u)
    (hcap : readNodeSet l base t x.mem u ⊆ Finset.range capNodes)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hkey : x.regs rKey = k)
    (hcur : x.regs rCur = u) (hact : x.regs rActive = 1)
    (hfound0 : x.regs rFound = 0) (hval0 : x.regs rVal = 0) :
    ∃ y, ExecWithin w lookupLoop x y ((16 * t + 21) * (l + 1) + 2) ∧
      y.mem = x.mem ∧
      y.regs rBase = base ∧
      y.regs rDeg = t ∧
      y.regs rFound = (if (BTree.lookup k (readTree l base t x.mem u)).isSome then 1 else 0) ∧
      y.regs rVal = (BTree.lookup k (readTree l base t x.mem u)).getD 0 := by
  induction l using Nat.strongRecOn generalizing u x with
  | ind l ih =>
    have hu_cap : u < capNodes :=
      Finset.mem_range.mp (hcap (self_mem_readNodeSet l base t x.mem u))
    obtain ⟨x₁, hstep, hb₁, hmem₁, hz₁, ho₁, hb₁_reg, hd₁, hst₁, hk₁, hbr⟩ :=
      lookupStep_spec ht hu_cap hv.numKeys_le hbdd hfit hz ho hbase hdeg hstride hkey hcur
    set m := numKeys base t x.mem u
    set slot := slotCount base t x.mem u k m
    have hsc := slotCount_spec (k := k) (fun _ _ => hs.keys_strict) m le_rfl
    by_cases hhit : slot < m ∧ keyAt base t x.mem u slot = k
    · simp only [hhit] at hbr
      obtain ⟨hfnd₁, hval₁, hact₁⟩ := hbr
      have hlk := lookup_readTree_eq_some hs hhit.1 hhit.2
      refine ⟨x₁, lookupLoop_of_stop hstep hz hact hz₁ hact₁, hmem₁, hb₁_reg, hd₁, ?_, ?_⟩ <;>
        simp only [hlk, hfnd₁, hval₁, Option.isSome_some, Option.getD_some, ↓reduceIte]
    · have hgt_all := keyAt_gt_of_slotCount_not_hit (fun _ _ => hs.keys_strict) hhit
      rcases l with _ | l
      · have hlf_ne : leafFlag base t x.mem u ≠ 0 := by simp [hv.leafFlag_eq]
        simp only [hhit, hlf_ne, ↓reduceIte] at hbr
        obtain ⟨hact₁, hfnd₁, hval₁⟩ := hbr
        have hne_all : ∀ i < m, keyAt base t x.mem u i ≠ k := fun i hi =>
          (lt_or_ge i slot).elim (fun hlt => (hsc.2.1 i hlt).ne) fun hge => (hgt_all i hge hi).ne'
        have hlk := lookup_readTree_leaf_none hs hne_all
        exact ⟨x₁, lookupLoop_of_stop hstep hz hact hz₁ hact₁, hmem₁, hb₁_reg, hd₁,
          by simp [hlk, hfnd₁, hfound0], by simp [hlk, hval₁, hval0]⟩
      · simp only [hhit, hv.leafFlag_eq, Nat.succ_ne_zero, ↓reduceIte] at hbr
        obtain ⟨hcur₁, hact₁, hfnd₁, hval₁⟩ := hbr
        have hslot_lt1 : slot < m + 1 := Nat.lt_succ_of_le hsc.1
        obtain ⟨y, hy_rec, hmem_y, hb_y, hd_y, hfnd_y, hval_y⟩ :=
          ih l (Nat.lt_succ_self l) hb₁ (hmem₁ ▸ hv.child_valid hslot_lt1)
            (hmem₁ ▸ hs.child_sorted hslot_lt1)
            (hmem₁ ▸ (child_subset_readNodeSet l base t x.mem u slot hslot_lt1).trans hcap)
            hz₁ ho₁ hb₁_reg hd₁ hst₁ hk₁ hcur₁ (hact₁.trans hact) (hfnd₁.trans hfound0)
            (hval₁.trans hval0)
        have hcond_in : (Cond.lt rZero rActive).Holds x := by
          simp only [Cond.holds_lt, hz, hact, Nat.zero_lt_one]
        have hlk := lookup_readTree_succ_eq_child hs hsc.1 hsc.2.1 hgt_all
        have : (16 * t + 21) * (l + 1 + 1) = (16 * t + 21) * (l + 1) + (16 * t + 21) :=
          Nat.mul_succ _ _
        rw [hmem₁, ← hlk] at hfnd_y hval_y
        exact ⟨y, (hstep.loop_iter hcond_in hy_rec).mono (by omega), hmem_y.trans hmem₁,
          hb_y, hd_y, hfnd_y, hval_y⟩

/-- `lookupCode` evaluates `BTree.lookup k tr` in at most `(16 * t + 21) * tr.height + 16`
standard Word-RAM instructions without modifying memory, preserving `Rep`. -/
theorem lookupCode_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x)
    (hkey : x.regs rKey = k) :
    ∃ y, ExecWithin w lookupCode x y ((16 * t + 21) * tr.height + 16) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.lookup k tr).isSome then 1 else 0) ∧
      y.regs rVal = (BTree.lookup k tr).getD 0 := by
  have hfit := hr.fits_arena
  have hbase := hr.base_eq
  have hdeg := hr.deg_eq
  have hbdd := hr.bounded
  have : base + 2 ≤ base + arenaWords t capNodes := by simp only [arenaWords]; omega
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  rcases hr.tree_spec with ⟨hcnt0, rfl⟩ | ⟨hcnt_pos, l, rfl, hv, hs, hrange⟩
  · wram_exec * [lookupCode, hcnt0]
    refine fun hb => ⟨by omega,
      ⟨hb, hr.two_le, by regs_frame, by regs_frame, hfit, hr.cnt_le_cap, Or.inl ⟨hcnt0, rfl⟩⟩,
      rfl, by wram_simp [BTree.lookup_leaf]; rfl, by wram_simp [BTree.lookup_leaf]; rfl⟩
  · have hcap1 : 1 ≤ capNodes := by have := hr.cnt_le_cap; omega
    have hst_le := stride_le_arena (base := base) (t := t) hcap1
    have h6t : t + t + (t + t + (t + t)) = 6 * t := by omega
    have hcnt_ne : x.mem (base + 1) ≠ 0 := by omega
    have hcap_sub : readNodeSet l base t x.mem (x.mem base) ⊆ Finset.range capNodes :=
      hrange.trans (Finset.range_mono hr.cnt_le_cap)
    wram_exec * [lookupCode, hcnt_ne, h6t]
    wram_call (lookupLoop_spec (l := l) (base := base) (capNodes := capNodes) (t := t)
        (u := x.mem base) (k := k) hr.two_le)
      with y ⟨hmem_y, hb_y, hd_y, hfnd_y, hval_y⟩
    case hbdd =>
      have := hbdd.2 (base + 1)
      have := hbdd.2 base
      wram_bounded <;> fits
    simp only [Data.set_mem] at hmem_y hfnd_y hval_y
    rw [hv.balanced_and_height.2]
    exact fun hb => ⟨by omega,
      ⟨hb, hr.two_le, hb_y, hd_y, hfit, hmem_y.symm ▸ hr.cnt_le_cap,
        hmem_y.symm ▸ Or.inr ⟨hcnt_pos, l, rfl, hv, hs, hrange⟩⟩,
      hmem_y, hfnd_y, hval_y⟩

/-- Logarithmic `O(t log_t n)` Word-RAM instruction bound for `lookupCode`. -/
theorem lookupCode_log_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x)
    (hkey : x.regs rKey = k) :
    ∃ y, ExecWithin w lookupCode x y
        ((16 * t + 21) * (Nat.log t ((tr.size + 1) / 2) + 1) + 16) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.lookup k tr).isSome then 1 else 0) ∧
      y.regs rVal = (BTree.lookup k tr).getD 0 := by
  obtain ⟨y, he, hrep, hmem, hfnd, hval⟩ := lookupCode_spec hr hkey
  have hle := Nat.mul_le_mul_left (16 * t + 21) hr.height_le_log
  exact ⟨y, he.mono (by omega), hrep, hmem, hfnd, hval⟩

/-- Complete flat Word-RAM lookup program (`lookupCode` followed by `halt rVal`). -/
def lookupProgram : Program .standard 20 := lookupCode.program rVal

/-- `lookupCode` does not read the runtime word width `w`. -/
theorem not_readsWidth_lookupCode : ¬lookupCode.ReadsWidth := by
  simp [lookupCode, lookupLoop, lookupStep, lookupBranch, lookupDescendOrStop,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_readsWidth_loadAndScan]

/-- `lookupCode` is deterministic (`rand`-free). -/
theorem isRandFree_lookupCode : lookupCode.IsRandFree := by
  simp [lookupCode, lookupLoop, lookupStep, lookupBranch, lookupDescendOrStop,
    Code.IsRandFree, isRandFree_loadAndScan]

/-- `lookupProgram` does not read the runtime word width `w`. -/
theorem not_readsWidth_lookupProgram : ¬lookupProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_lookupCode rVal

/-- `lookupProgram` is deterministic (`rand`-free). -/
theorem isRandFree_lookupProgram : lookupProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_lookupCode

/-- Complete halting flat-program specification of `lookupProgram`: runs in at most
`(16 * t + 21) * (Nat.log t ((tr.size + 1) / 2) + 1) + 17` Word-RAM instructions (charging the
final `halt`), halting with `(BTree.lookup k tr).getD 0` in `rVal`, the hit/miss bit in `rFound`
(distinguishing `some 0` from `none`), unchanged memory `y.mem = x.mem`, and preserved `Rep`. -/
theorem lookupProgram_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x)
    (hkey : x.regs rKey = k) :
    ∃ y steps,
      Runs w lookupProgram ⟨0, x⟩ ⟨lookupCode.size, y⟩ steps ∧
      step w lookupProgram ⟨lookupCode.size, y⟩ = .halt ((BTree.lookup k tr).getD 0) ∧
      steps + 1 ≤ (16 * t + 21) * (Nat.log t ((tr.size + 1) / 2) + 1) + 17 ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.lookup k tr).isSome then 1 else 0) ∧
      y.regs rVal = (BTree.lookup k tr).getD 0 := by
  obtain ⟨y, ⟨steps, hle, hexec⟩, hrep, hmem, hfnd, hval⟩ := lookupCode_log_spec hr hkey
  have hruns : Runs w lookupProgram ⟨0, x⟩ ⟨lookupCode.size, y⟩ steps := by
    simpa only [Nat.zero_add] using
      hexec.runs (pc := 0) (p := lookupProgram) (Program.Contains.self _).append_left
  have hhalt : step w lookupProgram ⟨0 + lookupCode.size, y⟩ = .halt (y.regs rVal) :=
    step_halt (by simp [lookupProgram, Code.program])
  rw [Nat.zero_add, hval] at hhalt
  exact ⟨y, steps, hruns, hhalt, by omega, hrep, hmem, hfnd, hval⟩

end Cslib.DataStructure.BTree.WordRAM
