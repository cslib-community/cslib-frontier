/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Append
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Tactic.Realize

/-!
# Client Tests for `LargeBlockPoolMetaProg.Append`

Exercises:
1. Ground-term 2-bucket SOSA-stride `BlockPoolLayout.Valid 14` witness `appendTestLayout`.
2. Framed client chain `initMetaProg` → `rawPostAppendMetaProg` → `{readNSideProg, readBktCountProg,
   toPhysProg}` preserving external B+-tree caller slot `10` in `bktMeta` via `BktMetaOtherFrame`.
3. End-to-end `RealizesBounded .exact` (`work = 0`) client composition via `realize` using
   `realizesBounded_rawPostAppendMeta` and `realizesBounded_readBktCount`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaAppend

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

private theorem ico_disj_list :
    ∀ {rs : List (ℕ × ℕ)},
      rs.Pairwise (fun x y => x.2 ≤ y.1) →
      List.Pairwise Disjoint (rs.map fun x => Set.Ico x.1 x.2)
  | [], _ => List.Pairwise.nil
  | _ :: _, .cons h₀ hrest =>
    List.Pairwise.cons
      (fun _ hm => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        exact Set.disjoint_left.mpr fun _ hx₁ hx₂ => by
          have := h₀ y hy
          simp only [Set.mem_Ico] at hx₁ hx₂
          omega)
      (ico_disj_list hrest)

/-- 2-bucket SOSA-stride ground-term `BlockPoolLayout` (`bktStride = 16`, `w = 14`). -/
@[expose] def appendTestLayout : BlockPoolLayout :=
  { M := 2, K := 64, maxSlabs := 2, maxBlks := 2, bktStride := 16, ptrBits := 11, w := 14,
    hdrBase := 0, bktMetaBase := 8, slabOfBase := 36, tailRingBase := 42,
    blkBase := 673, tailOwnerBase := 682 }

/-- Ground-term validity proof for `appendTestLayout`. -/
theorem appendTestLayout_valid : appendTestLayout.Valid 14 := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · dsimp only [appendTestLayout, BlockPoolLayout.hdrReg, BlockPoolLayout.bktMetaReg,
      BlockPoolLayout.slabOfReg, BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg,
      BlockPoolLayout.tailOwnerReg, BlockPoolLayout.reg, BlockPoolLayout.endOf,
      BlockPoolLayout.tailRingCap, packedWords]
    exact ico_disj_list (rs := [(0, 8), (8, 36), (36, 42), (42, 673), (673, 682), (682, 2294)])
      (by decide)
  · dsimp only [appendTestLayout, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

example :
    unresPushProg (appendTestLayout, 0) =
      (do
        let ulen ← Memory.read (appendTestLayout.hdrBase + 1)
        wrBlkArrProg (appendTestLayout, (4 * 0, 0))
        wrBlkArrProg (appendTestLayout, (4 * 0 + 1, ulen))
        wrBlkArrProg (appendTestLayout, (4 * ulen + 3, 0))
        Memory.write (appendTestLayout.hdrBase + 1) (ulen + 1)) :=
  rfl

example :
    allocTbForProg (appendTestLayout, 1) =
      (do
        let ft ← Memory.read (appendTestLayout.hdrBase + 3)
        if 0 < ft then
          let tb ← rdTailRingIdxProg
            (appendTestLayout, 6 * appendTestLayout.M * appendTestLayout.K + 2 * (ft - 1))
          Memory.write (appendTestLayout.hdrBase + 3) (ft - 1)
          wrBlkArrProg (appendTestLayout, (4 * 1 + 2, tb))
          wrTailRingIdxProg (appendTestLayout, (6 * appendTestLayout.M * appendTestLayout.K +
            2 * tb + 1, 1))
        else
          let tb ← Memory.read (appendTestLayout.hdrBase + 2)
          Memory.write (appendTestLayout.hdrBase + 2) (tb + 1)
          wrBlkArrProg (appendTestLayout, (4 * 1 + 2, tb))
          wrTailRingIdxProg (appendTestLayout, (6 * appendTestLayout.M * appendTestLayout.K +
            2 * tb + 1, 1))) :=
  rfl

example :
    rawPostAppendMetaProg (appendTestLayout, 0) =
      (do
        let nSide ← Memory.read (appendTestLayout.hdrBase + 0)
        let tbTop ← rdBlkArrProg (appendTestLayout, 4 * (nSide / appendTestLayout.K) + 2)
        let r_b ← rdBktMetaProg (appendTestLayout, appendTestLayout.bktStride * 0 + 1)
        let hd_b ← rdBktMetaProg (appendTestLayout, appendTestLayout.bktStride * 0 + 2)
        let bFull := nSide / appendTestLayout.K
        let rem := nSide % appendTestLayout.K
        let t_new := tbTop * appendTestLayout.K + rem
        let rk_new := (hd_b + r_b) % (6 * appendTestLayout.K)
        bindTailSlotProg (appendTestLayout, (0, (rk_new, t_new)))
        Memory.write (appendTestLayout.hdrBase + 0) (nSide + 1)
        wrBktMetaProg (appendTestLayout, (appendTestLayout.bktStride * 0 + 1, r_b + 1))
        if rem + 1 < appendTestLayout.K then
          pure ()
        else do
          unresPushProg (appendTestLayout, bFull)
          allocTbForProg (appendTestLayout, bFull + 1)
          wrBlkArrProg (appendTestLayout, (4 * (bFull + 1), 0))) :=
  rawPostAppendMetaProg_eq appendTestLayout 0

private theorem appendTestLayout_inFrontier {fr : ℕ} (hfr : 2294 ≤ fr) :
    appendTestLayout.inFrontier fr := by
  intro a ha
  simp only [BlockPoolLayout.footprint, Set.mem_union] at ha
  have hlt : ∀ {lo hi}, a ∈ Set.Ico lo hi → hi ≤ 2294 → a < fr := fun h hh =>
    (Set.mem_Ico.mp h).2.trans_le (hh.trans hfr)
  rcases ha with ((((h | h) | h) | h) | h) | h
  · exact hlt h (by decide : appendTestLayout.hdrBase + 8 ≤ 2294)
  · exact hlt h (by decide : appendTestLayout.endOf appendTestLayout.bktMetaBase
      (appendTestLayout.bktStride * appendTestLayout.M) ≤ 2294)
  · exact hlt h (by decide : appendTestLayout.endOf appendTestLayout.slabOfBase
      (appendTestLayout.M * appendTestLayout.maxSlabs) ≤ 2294)
  · exact hlt h (by decide : appendTestLayout.endOf appendTestLayout.tailRingBase
      appendTestLayout.tailRingCap ≤ 2294)
  · exact hlt h (by decide : appendTestLayout.endOf appendTestLayout.blkBase
      (4 * appendTestLayout.maxBlks) ≤ 2294)
  · exact hlt h (by decide : appendTestLayout.endOf appendTestLayout.tailOwnerBase
      (16 * appendTestLayout.M * appendTestLayout.K) ≤ 2294)

private theorem append_init_step :
    let s₀ : Memory.State :=
      ⟨writePacked appendTestLayout.bktMetaBase 11 14 (fun _ => 0) 26 13, 2500⟩
    let s₁ := (Memory.spec 14).clientState s₀ (initMetaProg appendTestLayout)
    Memory.WellFormed 14 s₁ ∧ s₁.frontier = 2500 ∧
    BlockPoolRep appendTestLayout (BlockPoolState.empty 2 64 2) s₁.mem ∧
    appendTestLayout.BktMetaOtherFrame s₀.mem s₁.mem ∧
    appendTestLayout.rdBktMeta s₀.mem 26 = 13 := by
  let s₀ : Memory.State :=
    ⟨writePacked appendTestLayout.bktMetaBase 11 14 (fun _ => 0) 26 13, 2500⟩
  have hwf : Memory.WellFormed 14 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀]
    by_cases ha : a ∈ Set.Ico appendTestLayout.bktMetaBase
        (appendTestLayout.bktMetaBase + packedWords 32 11 14)
    · exact writePacked_lt_two_pow (by decide) (fun _ => by decide) 26 13 a
    · rw [writePacked_outside (by decide) _ (by decide : 26 < 32) 13 ha]
      decide⟩
  obtain ⟨hw1, ft1, hrep1, hbo1⟩ := (framedTriple_iff_realization.mp
    (initMetaProg_framedTriple hwf appendTestLayout_valid
      (appendTestLayout_inFrontier (by decide)))).2.2.2
  dsimp only
  rw [clientState_width 14]
  exact ⟨hw1, ft1, hrep1, hbo1, readPacked_writePacked_self _ _ _ _ _ (by decide)⟩

/-- Seed caller sentinel `26 ↦ 13` in bucket `1`, run `initMetaProg` followed by
`rawPostAppendMetaProg (appendTestLayout, 1)`, and verify `BlockPoolRep`, `BktMetaOtherFrame`
preservation, and post-append metadata queries. -/
theorem init_then_rawPostAppend_framed_client :
    let s₀ : Memory.State :=
      ⟨writePacked appendTestLayout.bktMetaBase 11 14 (fun _ => 0) 26 13, 2500⟩
    let s₁ := (Memory.spec 14).clientState s₀ (initMetaProg appendTestLayout)
    let s₂ := (Memory.spec 14).clientState s₁ (rawPostAppendMetaProg (appendTestLayout, 1))
    s₂.frontier = 2500 ∧
    BlockPoolRep appendTestLayout ((BlockPoolState.empty 2 64 2).rawPostAppend 1) s₂.mem ∧
    appendTestLayout.BktMetaOtherFrame s₀.mem s₂.mem ∧
    appendTestLayout.rdBktMeta s₂.mem 26 = 13 ∧
    (Memory.spec 14).clientResult s₂ (readNSideProg appendTestLayout) = 1 ∧
    (Memory.spec 14).clientResult s₂ (readBktCountProg (appendTestLayout, 1)) = 1 ∧
    (Memory.spec 14).clientResult s₂ (toPhysProg (appendTestLayout, (1, 0))) = 0 := by
  obtain ⟨hw1, f1, hrep1, hbo1, hsent⟩ := append_init_step
  have hbal0 := BlockPoolState.empty_balanced (M := 2) (K := 64) (maxSlabs := 2)
    (by decide) (by decide)
  have hstep := hbal0.rawPostAppend_spec (b := 1) (by decide) (by decide)
  have hfr1 := f1.symm ▸ appendTestLayout_inFrontier (fr := 2500) (by decide)
  obtain ⟨_, ft2, hrep2, hbo2⟩ := (framedTriple_iff_realization.mp
    (rawPostAppendMetaProg_framedTriple hw1 appendTestLayout_valid hfr1 hrep1 hbal0
      (b := 1) (by decide) (by decide) (by decide) (by decide))).2.2.2
  have hfr2 := ft2.symm ▸ hfr1
  have hns := (framedTriple_iff_realization.mp (readNSideProg_framedTriple (w := 14)
    ((ft2.trans f1) ▸ (by decide : appendTestLayout.hdrBase < 2500)))).2.2.2.1
  have hrc := (framedTriple_iff_realization.mp (readBktCountProg_framedTriple
    appendTestLayout_valid hfr2 hrep2 (b := 1) (by decide))).2.2.2.1
  have hbc1 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).bktCount 1 = 1 := by
    simpa [BlockPoolState.bktCount, BlockPoolState.empty] using hstep.2.2.2.2.2.1
  have htp1 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).toPhys 1 0 = 0 := by
    simpa [BlockPoolState.bktCount, BlockPoolState.empty] using hstep.2.2.2.2.2.2.2.2.1
  have hrtp := (framedTriple_iff_realization.mp (toPhysProg_framedTriple appendTestLayout_valid
    hfr2 hrep2 hstep.1.core (b := 1) (loc := 0) (by decide) (hbc1 ▸ by decide))).2.2.2.1
  have hbo02 := hbo1.trans hbo2
  dsimp only
  rw [clientState_width 14 (rawPostAppendMetaProg (appendTestLayout, 1))]
  refine ⟨ft2.trans f1, hrep2, hbo02,
    (hbo02 1 (by decide) 10 (by decide) (by decide)).trans hsent,
    (clientResult_width 14 _ _).trans (hns.trans (hrep2.hdr_nSide.trans (by
      simpa [BlockPoolState.empty] using hstep.2.2.2.2.1))),
    (clientResult_width 14 _ _).trans (hrc.trans hbc1),
    (clientResult_width 14 _ _).trans (hrtp.trans htp1)⟩

/-- Composed metadata client performing `rawPostAppendMetaProg` followed by `readBktCountProg`. -/
@[expose] def appendThenReadCountProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, b) => do
    rawPostAppendMetaProg (L, b)
    readBktCountProg (L, b)

/-- End-to-end `RealizesBounded .exact` (`work = 0`) composition for `appendThenReadCountProg`. -/
theorem realizesBounded_appendThenReadCount :
    RealizesBounded .exact appendThenReadCountProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      RawPostAppendMetaPre (fun _ _ => 0) := by
  have ha := realizesBounded_rawPostAppendMeta
  have hrc := realizesBounded_readBktCount
  realize
  all_goals
    rcases d with ⟨L, b⟩
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hcap, hn_max, hn_fit⟩ := h
    have hft := framedTriple_iff_realization.mp
      (rawPostAppendMetaProg_framedTriple hmem hval hfr hrep hbal hb hcap hn_max hn_fit)
    have hstep := hbal.rawPostAppend_spec (hrep.M_eq ▸ hb) (hrep.maxSlabs_eq ▸ hrep.K_eq ▸ hcap)
    first
    | exact ⟨bp, hval, hfr, hrep, hbal, hb, hcap, hn_max, hn_fit⟩
    | exact ⟨bp.rawPostAppend b, hval, hft.2.2.2.2.1.symm ▸ hfr, hft.2.2.2.2.2.1, hstep.1.core, hb⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaAppend
