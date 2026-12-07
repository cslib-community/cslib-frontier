/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Append
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.BktTick
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaPopBack
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Tactic.Realize

/-!
# Tests for `LargeBlockPoolMetaProg.BktTick`

Exercises `bktTickOneMetaProg` over `popTestLayout` (`bktStride = 16`, `w = 14`), verifying framed
client execution (`initMetaProg` → `rawPostAppendMetaProg` → `bktTickOneMetaProg`),
`BktMetaOtherFrame` preservation of caller-owned bucket slots (`26 ↦ 13`),
`memoryCost_bktTickOneMetaProg`, and `RealizesBounded .exact` composition (`bktTickThenCountProg`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaBktTick

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaPopBack

private theorem tick_append_idle_facts :
    let bp₂ := (BlockPoolState.empty 2 64 2).rawPostAppend 1
    bp₂.actCode 1 = 0 ∧ bp₂.r 1 = 1 ∧ bp₂.q 1 = 0 ∧ bp₂.bktTickOne 1 = (bp₂, none) := by
  have hc0 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).actCode 1 = 0 := by
    unfold BlockPoolState.rawPostAppend BlockPoolState.rem BlockPoolState.bindTailSlot
      BlockPoolState.empty
    dsimp only
    decide
  have hr1 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).r 1 = 1 := by
    unfold BlockPoolState.rawPostAppend BlockPoolState.rem BlockPoolState.bindTailSlot
      BlockPoolState.empty
    dsimp only
    decide
  have hq0 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).q 1 = 0 := by
    unfold BlockPoolState.rawPostAppend BlockPoolState.rem BlockPoolState.bindTailSlot
      BlockPoolState.empty
    dsimp only
    decide
  refine ⟨hc0, hr1, hq0, ?_⟩
  have hK64 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).K = 64 := by
    unfold BlockPoolState.rawPostAppend BlockPoolState.rem BlockPoolState.bindTailSlot
      BlockPoolState.empty
    rfl
  have hm : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).maybeStartBktJob 1 =
      (BlockPoolState.empty 2 64 2).rawPostAppend 1 := by
    unfold BlockPoolState.maybeStartBktJob
    rw [ite_eq_right (not_not.mpr hc0), hr1, hq0, hK64, ite_eq_right (by omega),
      ite_eq_right (by omega)]
  unfold BlockPoolState.bktTickOne
  rw [hm]
  unfold BlockPoolState.actStepOne
  rw [ite_eq_left hc0]

/-- Seed caller sentinel `26 ↦ 13` in bucket `1`, run `initMetaProg` → `rawPostAppendMetaProg` →
`bktTickOneMetaProg`, and verify result `(0, (0, 0))`, `BlockPoolRep`, `BktMetaOtherFrame`,
post-step queries (`nSide = 1`, `bktCount 1 = 1`), and `1 ≤ memoryCost`. -/
theorem init_append_bktTickOne_idle_framed_client :
    let s₁ := (Memory.spec 14).clientState popTestInitState (initMetaProg popTestLayout)
    let s₂ := (Memory.spec 14).clientState s₁ (rawPostAppendMetaProg (popTestLayout, 1))
    let s₃ := (Memory.spec 14).clientState s₂ (bktTickOneMetaProg (popTestLayout, 1))
    let bp₂ := (BlockPoolState.empty 2 64 2).rawPostAppend 1
    let res₃ := (Memory.spec 14).clientResult s₂ (bktTickOneMetaProg (popTestLayout, 1))
    1 ≤ memoryCost (bktTickOneMetaProg (popTestLayout, 1)) s₂ ∧
    res₃ = (0, (0, 0)) ∧
    s₃.frontier = 3500 ∧ BlockPoolRep popTestLayout (bp₂.bktTickOne 1).1 s₃.mem ∧
    popTestLayout.BktMetaOtherFrame popTestInitState.mem s₃.mem ∧
    popTestLayout.rdBktMeta s₃.mem 26 = 13 ∧
    (Memory.spec 14).clientResult s₃ (readNSideProg popTestLayout) = 1 ∧
    (Memory.spec 14).clientResult s₃ (readBktCountProg (popTestLayout, 1)) = 1 := by
  obtain ⟨hw1, f1, hrep1, hbo1, hsent⟩ := pop_init_step
  have hbal0 := BlockPoolState.empty_balanced (M := 2) (K := 64) (maxSlabs := 2)
    (by decide) (by decide)
  have hfr1 := f1.symm ▸ popTestLayout_inFrontier (fr := 3500) (by decide)
  obtain ⟨hw2, f2, hrep2, hbo2⟩ := (framedTriple_iff_realization.mp
    (rawPostAppendMetaProg_framedTriple hw1 popTestLayout_valid hfr1 hrep1 hbal0
      (b := 1) (by decide) (by decide) (by decide) (by decide))).2.2.2
  have hstep := hbal0.rawPostAppend_spec (b := 1) (by decide) (by decide)
  have hfr2 := f2.symm ▸ hfr1
  obtain ⟨_, _, _, hbt_eq⟩ := tick_append_idle_facts
  have hft3 := bktTickOneMetaProg_framedTriple popTestLayout_valid hw2 hfr2 hrep2
    hstep.1 (b := 1) (by decide)
  obtain ⟨hr3, ft3, _, hrep3, hbo3⟩ := (framedTriple_iff_realization.mp hft3).2.2.2
  have hfr3 := ft3.symm ▸ hfr2
  have hns := (framedTriple_iff_realization.mp (readNSideProg_framedTriple (w := 14)
    ((ft3.trans (f2.trans f1)) ▸ (by decide : popTestLayout.hdrBase < 3500)))).2.2.2.1
  have hrc := (framedTriple_iff_realization.mp (readBktCountProg_framedTriple
    popTestLayout_valid hfr3 hrep3 (b := 1) (by decide))).2.2.2.1
  have hbo13 := hbo2.trans hbo3
  have hns2 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).nSide = 1 := by
    simpa [BlockPoolState.empty] using hstep.2.2.2.2.1
  have hcnt2 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).bktCount 1 = 1 := by
    simpa [BlockPoolState.bktCount, BlockPoolState.empty] using hstep.2.2.2.2.2.1
  dsimp only
  rw [clientState_width 14 (bktTickOneMetaProg (popTestLayout, 1)),
    clientState_width 14 (rawPostAppendMetaProg (popTestLayout, 1)),
    clientResult_width 14 (bktTickOneMetaProg (popTestLayout, 1))]
  refine ⟨memoryCost_bktTickOneMetaProg _ _,
    (hr3.trans (congrArg (fun p => encOptSwap p.2) hbt_eq)).trans rfl,
    ft3.trans (f2.trans f1), hrep3, hbo1.trans hbo13,
    (hbo13 1 (by decide) 10 (by decide) (by decide)).trans hsent,
    (clientResult_width 14 _ _).trans
      (hns.trans (hrep3.hdr_nSide.trans ((congrArg (fun p => p.1.nSide) hbt_eq).trans hns2))),
    (clientResult_width 14 _ _).trans
      (hrc.trans ((congrArg (fun p => p.1.bktCount 1) hbt_eq).trans hcnt2))⟩

/-- Composed client performing `bktTickOneMetaProg` then `readBktCountProg` on bucket `b`. -/
@[expose] def bktTickThenCountProg : BlockPoolLayout × ℕ → Memory.Prog ((ℕ × (ℕ × ℕ)) × ℕ)
  | (L, b) => do
    let r ← bktTickOneMetaProg (L, b)
    let c ← readBktCountProg (L, b)
    pure (r, c)

/-- End-to-end `RealizesBounded .exact` (`work = 0`) composition for `bktTickThenCountProg`. -/
theorem realizesBounded_bktTickThenCount :
    RealizesBounded .exact bktTickThenCountProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × ℕ))
      BktTickOneMetaPre (fun _ _ => 0) := by
  have hb := realizesBounded_bktTickOneMeta
  have hc := realizesBounded_readBktCount
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, t, hval, hfr, hrep, hsi, hb_lt⟩ := h
    obtain ⟨_, ft, _, hrep', _⟩ := (framedTriple_iff_realization.mp
      (bktTickOneMetaProg_framedTriple hval hmem hfr hrep hsi hb_lt)).2.2.2
    have hbt := hsi.bktTickOne_spec.{0} (hrep.M_eq ▸ hb_lt)
    rcases hst : bp.bktTickOne b with ⟨bp', osw⟩
    rw [hst] at hbt hrep'
    dsimp only at hbt hrep'
    first
    | exact ⟨bp, t, hval, hfr, hrep, hsi, hb_lt⟩
    | exact ⟨bp', hval, ft.symm ▸ hfr, hrep', hbt.1.core, hb_lt⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaBktTick
