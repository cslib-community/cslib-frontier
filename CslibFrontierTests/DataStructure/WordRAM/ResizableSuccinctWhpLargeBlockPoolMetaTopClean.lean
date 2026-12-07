/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaPopBack
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Tactic.Realize

/- Tests for `LargeBlockPoolMetaProg.OwnerOf` and `LargeBlockPoolMetaProg.TopClean`. -/

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaTopClean

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaPopBack
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

private theorem append1_topClean_facts :
    let bp₂ := (BlockPoolState.empty 2 64 2).rawPostAppend 1
    bp₂.StepInv 0 0 ∧ bp₂.nSide = 1 ∧ bp₂.bktCount 1 = 1 ∧ bp₂.ownerOf 0 = (1, 0) ∧
    bp₂.topCleanOne = (bp₂, none) := by
  have hbal0 := BlockPoolState.empty_balanced (M := 2) (K := 64) (maxSlabs := 2)
    (by decide) (by decide)
  have hstep := hbal0.rawPostAppend_spec (b := 1) (by decide) (by decide)
  have hns : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).nSide = 1 := by
    simpa [BlockPoolState.empty] using hstep.2.2.2.2.1
  have hcnt : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).bktCount 1 = 1 := by
    simpa [BlockPoolState.bktCount, BlockPoolState.empty] using hstep.2.2.2.2.2.1
  have hown : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).ownerOf 0 = (1, 0) := by
    unfold BlockPoolState.ownerOf BlockPoolState.rawPostAppend BlockPoolState.bindTailSlot
      BlockPoolState.empty BlockPoolState.effBlk BlockPoolState.rem
    decide
  have htc : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).topCleanOne =
      ((BlockPoolState.empty 2 64 2).rawPostAppend 1, none) := by
    unfold BlockPoolState.topCleanOne BlockPoolState.bFull
    have hK : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).K = 64 := rfl
    rw [hns, hK, ite_eq_left (by decide)]
  refine ⟨⟨hstep.1.core, hstep.1.bktCount_le, Nat.zero_le _, fun _ => by
      unfold BlockPoolState.BktHyst BlockPoolState.rawPostAppend BlockPoolState.rem
        BlockPoolState.bindTailSlot BlockPoolState.empty Function.update
      decide, fun b' hb' _ => by
      by_cases hb1 : b' = 1
      · subst hb1
        unfold BlockPoolState.BktHyst BlockPoolState.rawPostAppend BlockPoolState.rem
          BlockPoolState.bindTailSlot BlockPoolState.empty Function.update
        decide
      · exact hstep.1.hyst_other b' hb' hb1, hstep.1.low_blk, hstep.1.low_swap⟩,
    hns, hcnt, hown, htc⟩

private theorem append1_mem_facts :
    let s₁ := (Memory.spec 14).clientState popTestInitState (initMetaProg popTestLayout)
    let s₂ := (Memory.spec 14).clientState s₁ (rawPostAppendMetaProg (popTestLayout, 1))
    Memory.WellFormed 14 s₂ ∧ popTestLayout.inFrontier s₂.frontier ∧
    BlockPoolRep popTestLayout ((BlockPoolState.empty 2 64 2).rawPostAppend 1) s₂.mem ∧
    popTestLayout.BktMetaOtherFrame popTestInitState.mem s₂.mem ∧
    popTestLayout.rdBktMeta s₂.mem 26 = 13 ∧ s₂.frontier = 3500 := by
  obtain ⟨hw1, f1, hrep1, hbo1, hsent⟩ := pop_init_step
  have hbal0 := BlockPoolState.empty_balanced (M := 2) (K := 64) (maxSlabs := 2)
    (by decide) (by decide)
  have hfr1 := f1.symm ▸ popTestLayout_inFrontier (fr := 3500) (by decide)
  obtain ⟨hw2, f2, hrep2, hbo2⟩ := (framedTriple_iff_realization.mp
    (rawPostAppendMetaProg_framedTriple hw1 popTestLayout_valid hfr1 hrep1 hbal0
      (b := 1) (by decide) (by decide) (by decide) (by decide))).2.2.2
  rw [← clientState_width 14 (rawPostAppendMetaProg (popTestLayout, 1))] at hw2 f2 hrep2 hbo2
  exact ⟨hw2, f2.symm ▸ hfr1, hrep2, hbo1.trans hbo2,
    (hbo2 1 (by decide) 10 (by decide) (by decide)).trans hsent, f2.trans f1⟩

/-- Framed client test for `ownerOfProg` and `topCleanOneMetaProg` after appending one item. -/
public theorem init_append_ownerOf_topClean_framed_client :
    let s₁ := (Memory.spec 14).clientState popTestInitState (initMetaProg popTestLayout)
    let s₂ := (Memory.spec 14).clientState s₁ (rawPostAppendMetaProg (popTestLayout, 1))
    let s₃ := (Memory.spec 14).clientState s₂ (topCleanOneMetaProg popTestLayout)
    let bp₂ := (BlockPoolState.empty 2 64 2).rawPostAppend 1
    (Memory.spec 14).clientResult s₂ (ownerOfProg (popTestLayout, 0)) = (1, 0) ∧
    1 ≤ memoryCost (topCleanOneMetaProg popTestLayout) s₂ ∧
    (Memory.spec 14).clientResult s₂ (topCleanOneMetaProg popTestLayout) = (0, (0, 0)) ∧
    s₃.frontier = 3500 ∧ BlockPoolRep popTestLayout bp₂.topCleanOne.1 s₃.mem ∧
    popTestLayout.BktMetaOtherFrame popTestInitState.mem s₃.mem ∧
    popTestLayout.rdBktMeta s₃.mem 26 = 13 ∧
    (Memory.spec 14).clientResult s₃ (readNSideProg popTestLayout) = 1 ∧
    (Memory.spec 14).clientResult s₃ (readBktCountProg (popTestLayout, 1)) = 1 := by
  obtain ⟨hw2, hfr2, hrep2, hbo12, hsent2, f12⟩ := append1_mem_facts
  obtain ⟨hsi0, hns2, hcnt2, hown2, htc_eq⟩ := append1_topClean_facts
  have hown_r := (framedTriple_iff_realization.mp (ownerOfProg_framedTriple popTestLayout_valid
    hfr2 hrep2 hsi0.core (p := 0) (hns2 ▸ by decide))).2.2.2.1
  obtain ⟨hr3, ft3, _, hrep3, hbo3⟩ := (framedTriple_iff_realization.mp
    (topCleanOneMetaProg_framedTriple popTestLayout_valid hw2 hfr2 hrep2 hsi0)).2.2.2
  have hfr3 := ft3.symm ▸ hfr2
  have hns := (framedTriple_iff_realization.mp (readNSideProg_framedTriple (w := 14)
    ((ft3.trans f12) ▸ (by decide : popTestLayout.hdrBase < 3500)))).2.2.2.1
  have hrc := (framedTriple_iff_realization.mp (readBktCountProg_framedTriple
    popTestLayout_valid hfr3 hrep3 (b := 1) (by decide))).2.2.2.1
  dsimp only
  rw [clientState_width 14 (topCleanOneMetaProg popTestLayout),
    clientResult_width 14 (ownerOfProg (popTestLayout, 0)),
    clientResult_width 14 (topCleanOneMetaProg popTestLayout)]
  refine ⟨hown_r.trans hown2, memoryCost_topCleanOneMetaProg _ _,
    (hr3.trans (congrArg (fun p => encOptSwap p.2) htc_eq)).trans rfl,
    ft3.trans f12, hrep3, hbo12.trans hbo3,
    (hbo3 1 (by decide) 10 (by decide) (by decide)).trans hsent2,
    (clientResult_width 14 _ _).trans
      (hns.trans (hrep3.hdr_nSide.trans ((congrArg (fun p => p.1.nSide) htc_eq).trans hns2))),
    (clientResult_width 14 _ _).trans
      (hrc.trans ((congrArg (fun p => p.1.bktCount 1) htc_eq).trans hcnt2))⟩

/-- Composed client performing `topCleanOneMetaProg` then `readBktCountProg`. -/
@[expose] public def topCleanThenCountProg : BlockPoolLayout × ℕ → Memory.Prog ((ℕ × (ℕ × ℕ)) × ℕ)
  | (L, b) => do
    let r ← topCleanOneMetaProg L
    let c ← readBktCountProg (L, b)
    pure (r, c)

/-- End-to-end `RealizesBounded .exact` composition for `topCleanThenCountProg`. -/
public theorem realizesBounded_topCleanThenCount :
    RealizesBounded .exact topCleanThenCountProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × ℕ))
      (fun w (L, b) s => ∃ bp b₀, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
        bp.StepInv b₀ 0 ∧ b < L.M) (fun _ _ => 0) := by
  have ht := realizesBounded_topCleanOneMeta
  have hc := realizesBounded_readBktCount
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, b₀, hval, hfr, hrep, hsi, hb_lt⟩ := h
    obtain ⟨_, ft, _, hrep', _⟩ := (framedTriple_iff_realization.mp
      (topCleanOneMetaProg_framedTriple hval hmem hfr hrep hsi)).2.2.2
    have htc := hsi.topCleanOne_debt_spec.{0}
    rcases hst : bp.topCleanOne with ⟨bp', osw⟩
    rw [hst] at htc hrep'
    first
    | exact ⟨bp, b₀, hval, hfr, hrep, hsi⟩
    | exact ⟨bp', hval, ft.symm ▸ hfr, hrep', htc.1.core, hb_lt⟩

private theorem native_ownerOf_hd :
    ∀ i : Fin 14, Fits 14 (WordEncoding.encode (popTestLayout, 0) i) := fun i => by
  fin_cases i
  all_goals exact by decide

/-- Native `ExecBounded 14` + `¬Code.ReadsWidth` + `y ≠ x` witness for `realizesBounded_ownerOf`. -/
public theorem native_ownerOf_exec_witness :
    let s₁ := (Memory.spec 14).clientState popTestInitState (initMetaProg popTestLayout)
    let s₂ := (Memory.spec 14).clientState s₁ (rawPostAppendMetaProg (popTestLayout, 1))
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 14 → Fin r) (out : Fin 2 → Fin r)
      (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = s₂.mem ∧ x.regs fr = s₂.frontier ∧
      x.regs ∘ src = WordEncoding.encode (popTestLayout, 0) ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (ownerOfProg (popTestLayout, 0)) (memoryState fr x) + 1)) ∧
      memoryState fr y =
        (Memory.spec 14).clientState (memoryState fr x) (ownerOfProg (popTestLayout, 0)) ∧
      y.regs (out 0) = 1 ∧ y.regs (out 1) = 0 ∧ y ≠ x := by
  obtain ⟨hw2, hfr2, hrep2, _⟩ := append1_mem_facts
  obtain ⟨hsi0, hns2, _, hown2, _⟩ := append1_topClean_facts
  have hft := ownerOfProg_framedTriple popTestLayout_valid hfr2 hrep2 hsi0.core (p := 0)
    (hns2 ▸ by decide)
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hxin, hxout, hy, hm, hout⟩ :=
    runNativeBounded realizesBounded_ownerOf hw2.frontier_fits hw2.mem_fits native_ownerOf_hd
      ⟨_, popTestLayout_valid, hfr2, hrep2, hsi0.core, hns2 ▸ by decide⟩
      (framedTriple_iff_realization.mp hft).1
  have hr := (framedTriple_iff_realization.mp hft).2.2.2.1
  rw [clientResult_width 14, (Memory.State.ext hxmem hxfr : memoryState fr x = _)] at hout
  have ho0 : y.regs (out 0) = 1 := by
    rw [hout 0, hr, hown2]
    rfl
  exact ⟨r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxin, hy, hm, ho0, by
      rw [hout 1, hr, hown2]
      rfl,
    fun heq => Nat.one_ne_zero
      ((ho0.symm.trans (congrArg (fun st : Data r => st.regs (out 0)) heq)).trans (hxout 0))⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaTopClean
