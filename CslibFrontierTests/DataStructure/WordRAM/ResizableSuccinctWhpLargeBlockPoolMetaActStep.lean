/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.ActStep
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Append
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaPopBack
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Tactic.Realize

/-!
# Tests for `LargeBlockPoolMetaProg.ActStep`

Exercises `actStepOneProg` over `popTestLayout` (`bktStride = 16`, `w = 14`), verifying framed
client execution (`initMetaProg` → `rawPostAppendMetaProg` → `actStepOneProg`),
`BktMetaOtherFrame` preservation of caller-owned bucket slots (`26 ↦ 13`),
`memoryCost_actStepOneProg`, and `RealizesBounded .exact` composition (`actStepThenCountProg`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaActStep

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaPopBack

/-- Seed caller sentinel `26 ↦ 13` in bucket `1`, run `initMetaProg` → `rawPostAppendMetaProg` →
`actStepOneProg`, and verify result `(0, (0, 0))`, `BlockPoolRep`, `BktMetaOtherFrame`,
post-step queries (`nSide = 1`, `bktCount 1 = 1`), and `1 ≤ memoryCost`. -/
theorem init_append_actStepOne_idle_framed_client :
    let s₁ := (Memory.spec 14).clientState popTestInitState (initMetaProg popTestLayout)
    let s₂ := (Memory.spec 14).clientState s₁ (rawPostAppendMetaProg (popTestLayout, 1))
    let s₃ := (Memory.spec 14).clientState s₂ (actStepOneProg (popTestLayout, 1))
    let bp₂ := (BlockPoolState.empty 2 64 2).rawPostAppend 1
    let res₃ := (Memory.spec 14).clientResult s₂ (actStepOneProg (popTestLayout, 1))
    1 ≤ memoryCost (actStepOneProg (popTestLayout, 1)) s₂ ∧
    res₃ = (0, (0, 0)) ∧
    s₃.frontier = 3500 ∧ BlockPoolRep popTestLayout (bp₂.actStepOne 1).1 s₃.mem ∧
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
  have hc0 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).actCode 1 = 0 := by
    unfold BlockPoolState.rawPostAppend BlockPoolState.rem BlockPoolState.bindTailSlot
      BlockPoolState.empty
    dsimp only
    decide
  have hft3 := actStepOneProg_framedTriple popTestLayout_valid hw2 hfr2 hrep2
    hstep.1.core (b := 1) (by decide) (fun h => absurd (hc0 ▸ h) (by decide))
  obtain ⟨_, ft3, _, hrep3, hbo3⟩ := (framedTriple_iff_realization.mp hft3).2.2.2
  have hr3 := (framedTriple_iff_realization.mp hft3).2.2.2.1
  have hact_eq : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).actStepOne 1 =
      ((BlockPoolState.empty 2 64 2).rawPostAppend 1, none) := by
    unfold BlockPoolState.actStepOne
    rw [ite_eq_left hc0]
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
  have hact_spec := hstep.1.core.actStepOne_spec.{0} (b := 1) (by decide)
    (fun h => absurd (hc0 ▸ h) (by decide))
  have hact_cnt := hact_spec.bktCount 1
  have hact_ns := hact_spec.nSide
  dsimp only
  rw [clientState_width 14 (actStepOneProg (popTestLayout, 1)),
    clientState_width 14 (rawPostAppendMetaProg (popTestLayout, 1)),
    clientResult_width 14 (actStepOneProg (popTestLayout, 1))]
  refine ⟨memoryCost_actStepOneProg _ _,
    (hr3.trans (congrArg (fun p => encOptSwap p.2) hact_eq)).trans rfl,
    ft3.trans (f2.trans f1), hrep3, hbo1.trans hbo13,
    (hbo13 1 (by decide) 10 (by decide) (by decide)).trans hsent,
    (clientResult_width 14 _ _).trans (hns.trans (hrep3.hdr_nSide.trans (hact_ns.trans hns2))),
    (clientResult_width 14 _ _).trans (hrc.trans (hact_cnt.trans hcnt2))⟩

/-- Composed client performing `actStepOneProg` then `readBktCountProg` on bucket `b`. -/
@[expose] def actStepThenCountProg : BlockPoolLayout × ℕ → Memory.Prog ((ℕ × (ℕ × ℕ)) × ℕ)
  | (L, b) => do
    let r ← actStepOneProg (L, b)
    let c ← readBktCountProg (L, b)
    pure (r, c)

/-- End-to-end `RealizesBounded .exact` (`work = 0`) composition for `actStepThenCountProg`. -/
theorem realizesBounded_actStepThenCount :
    RealizesBounded .exact actStepThenCountProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × ℕ))
      ActStepOneMetaPre (fun _ _ => 0) := by
  have ha := realizesBounded_actStepOne
  have hc := realizesBounded_readBktCount
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hprom_q⟩ := h
    obtain ⟨_, ft, _, hrep', _⟩ := (framedTriple_iff_realization.mp
      (actStepOneProg_framedTriple hval hmem hfr hrep hcv hb hprom_q)).2.2.2
    have hact := hcv.actStepOne_spec.{0} (hrep.M_eq ▸ hb)
      (fun h => hrep.maxSlabs_eq ▸ hprom_q (hrep.K_eq ▸ h))
    rcases hst : bp.actStepOne b with ⟨bp', osw⟩
    rw [hst] at hact hrep'
    dsimp only at hact hrep'
    first
    | exact ⟨bp, hval, hfr, hrep, hcv, hb, hprom_q⟩
    | exact ⟨bp', hval, ft.symm ▸ hfr, hrep', hact.coreValid, hb⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaActStep
