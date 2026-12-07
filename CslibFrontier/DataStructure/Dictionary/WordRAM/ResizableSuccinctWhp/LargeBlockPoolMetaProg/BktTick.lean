/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.PopBack
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.ActStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Append
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Bucket-Tick Metadata Program for `BlockPoolState`

Implements `bktTickOneMetaProg`, compiling `BlockPoolState.bktTickOne` (`maybeStartBktJob`
followed by `actStepOne`) into Word-RAM metadata operations over `BlockPoolLayout` (`cost ≤ 156`),
together with `Memory.FramedTriple` (`bktTickOneMetaProg_framedTriple`, preserving
`BktMetaOtherFrame`) and parameter-free `RealizesBounded .exact` (`work = 0`) certificates
(`realizesBounded_bktTickOneMeta`).

This module is an intermediate Word-RAM realization building block supporting the external
hash-table dictionary targets (`#3167`, `#5356`), adapting the abstract `BlockPoolState`
specification directly to the packed six-region `BlockPoolLayout` representation.

## Main definitions & results

- `bktTickOneMetaProg`: compiles `BlockPoolState.bktTickOne` (`cost ≤ 156`).
- `memoryCost_bktTickOneMetaProg`: unconditional lower bound `1 ≤ memoryCost`.
- `BktTickOneMetaPre`: safety precondition for `bktTickOneMetaProg` realization.
- `bktTickOneMetaProg_framedTriple`: `Memory.FramedTriple` preserving `BktMetaOtherFrame`.
- `realizesBounded_bktTickOneMeta`: parameter-free `RealizesBounded .exact` certificate.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization

private theorem BlockPoolState.StepInv.prom_q_lt {bp : BlockPoolState} {b0 t b : ℕ}
    (hsi : bp.StepInv b0 t)
    (hb : b < bp.M) (hcK : bp.actCode b = bp.K) : bp.q b < bp.maxSlabs := by
  have hK := hsi.core.K_ge
  have hh : bp.BktHyst b (if b = b0 then t else 0) := by
    split_ifs with h
    · subst h
      exact hsi.hyst_tick hb
    · exact hsi.hyst_other b hb h
  have hcur : bp.actCur b = bp.K - 1 := by
    rw [BlockPoolState.actCur_of_val hcK, ite_eq_right (by omega), ite_eq_left le_rfl]
  unfold BlockPoolState.BktHyst at hh
  rw [ite_eq_right (by omega), ite_eq_left hcK.le] at hh
  have ht_le : (if b = b0 then t else 0) ≤ 16 := by
    split_ifs
    · exact hsi.t_le
    · omega
  have hbc := hsi.bktCount_le b hb
  unfold BlockPoolState.bktCount at hbc
  have hr : bp.K ≤ bp.r b - bp.actCur b := by omega
  have hlt : bp.q b * bp.K < bp.maxSlabs * bp.K := by omega
  exact Nat.lt_of_mul_lt_mul_right hlt

private theorem findPromoteIdx_of_cases (bp : BlockPoolState) :
    let g := fun i => i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨
        (bp.unresStack i ≠ bp.topSwapDst ∧ bp.unresStack i ≠ bp.topSwapSrc))
    (if g 0 then 0 else if g 1 then 1 else if g 2 then 2 else if g 3 then 3 else 4) =
      bp.findPromoteIdx := by
  dsimp only
  by_cases h0 : 0 < bp.unresLen ∧ bp.unresStack 0 + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨ (bp.unresStack 0 ≠ bp.topSwapDst ∧ bp.unresStack 0 ≠ bp.topSwapSrc))
  · rw [ite_eq_left h0]
    exact (bp.findPromoteIdx_eq_of_first (i := 0) (by decide) h0 fun _ h => by omega).symm
  rw [ite_eq_right h0]
  by_cases h1 : 1 < bp.unresLen ∧ bp.unresStack 1 + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨ (bp.unresStack 1 ≠ bp.topSwapDst ∧ bp.unresStack 1 ≠ bp.topSwapSrc))
  · rw [ite_eq_left h1]
    refine (bp.findPromoteIdx_eq_of_first (i := 1) (by decide) h1 fun j hj => ?_).symm
    rcases Nat.lt_one_iff.mp hj with rfl
    exact h0
  rw [ite_eq_right h1]
  by_cases h2 : 2 < bp.unresLen ∧ bp.unresStack 2 + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨ (bp.unresStack 2 ≠ bp.topSwapDst ∧ bp.unresStack 2 ≠ bp.topSwapSrc))
  · rw [ite_eq_left h2]
    refine (bp.findPromoteIdx_eq_of_first (i := 2) (by decide) h2 fun j hj => ?_).symm
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact h0
    · exact h1
  rw [ite_eq_right h2]
  by_cases h3 : 3 < bp.unresLen ∧ bp.unresStack 3 + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨ (bp.unresStack 3 ≠ bp.topSwapDst ∧ bp.unresStack 3 ≠ bp.topSwapSrc))
  · rw [ite_eq_left h3]
    refine (bp.findPromoteIdx_eq_of_first (i := 3) (by decide) h3 fun j hj => ?_).symm
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  rw [ite_eq_right h3]
  have hlt4 : ∀ j < 4, ¬(j < bp.unresLen ∧ bp.unresStack j + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨
        (bp.unresStack j ≠ bp.topSwapDst ∧ bp.unresStack j ≠ bp.topSwapSrc))) := fun j hj => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  by_cases h4 : 4 < bp.unresLen ∧ bp.unresStack 4 + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨ (bp.unresStack 4 ≠ bp.topSwapDst ∧ bp.unresStack 4 ≠ bp.topSwapSrc))
  · exact (bp.findPromoteIdx_eq_of_first (i := 4) (by decide) h4 hlt4).symm
  · exact (bp.findPromoteIdx_eq_fallback fun j hj =>
      if hj4 : j < 4 then hlt4 j hj4 else (by omega : j = 4) ▸ h4).symm

private def findPromoteHdrProg : BlockPoolLayout → Memory.Prog (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))
  | L => do
    let nSide ← Memory.read (L.hdrBase + 0)
    let ulen ← Memory.read (L.hdrBase + 1)
    let tsAct ← Memory.read (L.hdrBase + 4)
    let tsSrc ← Memory.read (L.hdrBase + 5)
    let tsDst ← Memory.read (L.hdrBase + 6)
    pure (nSide / L.K, (ulen, (tsAct, (tsSrc, tsDst))))

private def findPromoteCandProg :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) → Memory.Prog ℕ
  | (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, i)))))) => do
    let p ← rdBlkArrProg (L, 4 * i + 3)
    if i < ulen ∧ (3 ≤ bFull ∧ p ≤ bFull - 3) ∧
        (tsAct = 0 ∨ (p ≠ tsDst ∧ p ≠ tsSrc)) then
      pure 1
    else
      pure 0

private def findPromoteTail23Prog :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog ℕ
  | (L, (bFull, (ulen, (tsAct, (tsSrc, tsDst))))) => do
    let c2 ← findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, 2))))))
    if c2 = 1 then pure 2
    else
      let c3 ← findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, 3))))))
      if c3 = 1 then pure 3 else pure 4

private def findPromoteBodyProg :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog ℕ
  | (L, (bFull, (ulen, (tsAct, (tsSrc, tsDst))))) => do
    let c0 ← findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, 0))))))
    if c0 = 1 then pure 0
    else
      let c1 ← findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, 1))))))
      if c1 = 1 then pure 1 else findPromoteTail23Prog (L, (bFull, (ulen, (tsAct, (tsSrc, tsDst)))))

private def findPromoteIdxProg : BlockPoolLayout → Memory.Prog ℕ
  | L => do
    let st ← findPromoteHdrProg L
    findPromoteBodyProg (L, st)

private theorem findPromoteCand_ft {w bFull ulen tsAct tsSrc tsDst i : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hi : 4 * i + 3 < 4 * L.maxBlks) :
    Memory.FramedTriple w s₀
      (findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, i))))))) 2 ∅ fun r t =>
      r = (if i < ulen ∧ L.rdUnresStack s₀.mem i + 3 ≤ bFull ∧
        (tsAct = 0 ∨ (L.rdUnresStack s₀.mem i ≠ tsDst ∧ L.rdUnresStack s₀.mem i ≠ tsSrc))
        then 1 else 0) ∧ t = s₀ := by
  unfold findPromoteCandProg
  refine (show Memory.FramedTriple w s₀ _ (2 + 0) ∅ _ from ?_).mono (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq (ft_rdBlk hval hfr hi) (Set.empty_subset _) ?_
  refine Memory.FramedTriple.ite
    (fun hg => Memory.FramedTriple.pure (c := 0) ⟨by
      have hg' : i < ulen ∧ L.rdUnresStack s₀.mem i + 3 ≤ bFull ∧
          (tsAct = 0 ∨ (L.rdUnresStack s₀.mem i ≠ tsDst ∧ L.rdUnresStack s₀.mem i ≠ tsSrc)) := by
        rcases hg with ⟨h1, ⟨h2a, h2b⟩, h3⟩
        dsimp [BlockPoolLayout.rdUnresStack]
        exact ⟨h1, by omega, h3⟩
      exact (ite_eq_left hg').symm, rfl⟩)
    (fun hg => Memory.FramedTriple.pure (c := 0) ⟨by
      have hg' : ¬(i < ulen ∧ L.rdUnresStack s₀.mem i + 3 ≤ bFull ∧
          (tsAct = 0 ∨ (L.rdUnresStack s₀.mem i ≠ tsDst ∧ L.rdUnresStack s₀.mem i ≠ tsSrc))) := by
        intro ⟨h1, h2, h3⟩
        dsimp [BlockPoolLayout.rdUnresStack] at h2
        exact hg ⟨h1, ⟨by omega, by omega⟩, h3⟩
      exact (ite_eq_right hg').symm, rfl⟩)

private theorem findPromoteCand_guard_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) {i : ℕ} (hi_u : i < bp.unresLen)
    (hi_m : 4 * i + 3 < 4 * L.maxBlks) :
    Memory.FramedTriple w s₀
      (findPromoteCandProg (L, (bp.bFull, (bp.unresLen,
        (bp.topSwapAct, (bp.topSwapSrc, (bp.topSwapDst, i))))))) 2 ∅ fun r t =>
      r = (if i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull ∧
        (bp.topSwapAct = 0 ∨ (bp.unresStack i ≠ bp.topSwapDst ∧ bp.unresStack i ≠ bp.topSwapSrc))
        then 1 else 0) ∧ t = s₀ := by
  simpa only [hrep.unresStack i hi_u] using findPromoteCand_ft hval hfr hi_m

private theorem findPromoteTail23_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (h5 : 5 ≤ bp.unresLen)
    (hg0 : ¬(0 < bp.unresLen ∧ bp.unresStack 0 + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨ (bp.unresStack 0 ≠ bp.topSwapDst ∧ bp.unresStack 0 ≠ bp.topSwapSrc))))
    (hg1 : ¬(1 < bp.unresLen ∧ bp.unresStack 1 + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨ (bp.unresStack 1 ≠ bp.topSwapDst ∧ bp.unresStack 1 ≠ bp.topSwapSrc)))) :
    Memory.FramedTriple w s₀
      (findPromoteTail23Prog (L, (bp.bFull, (bp.unresLen,
        (bp.topSwapAct, (bp.topSwapSrc, bp.topSwapDst)))))) 4 ∅ fun r t =>
      r = bp.findPromoteIdx ∧ t = s₀ := by
  have hle : 5 ≤ L.maxBlks :=
    (h5.trans hcv.unresLen_le_bFull).trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)).le
  unfold findPromoteTail23Prog
  refine (show Memory.FramedTriple w s₀ _ (2 + (2 + 0)) ∅ _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq
    (findPromoteCand_guard_ft hval hfr hrep (i := 2) (by omega) (by omega)) (Set.empty_subset _)
    (Memory.FramedTriple.ite
    (fun h2 => (Memory.FramedTriple.pure (c := 0) ⟨by
      have h2' : 2 < bp.unresLen ∧ bp.unresStack 2 + 3 ≤ bp.bFull ∧
          (bp.topSwapAct = 0 ∨
            (bp.unresStack 2 ≠ bp.topSwapDst ∧ bp.unresStack 2 ≠ bp.topSwapSrc)) := by
        by_contra hc
        rw [ite_eq_right hc] at h2
        exact absurd h2 (by decide)
      rw [← findPromoteIdx_of_cases bp, ite_eq_right hg0, ite_eq_right hg1, ite_eq_left h2']
      , rfl⟩).mono (by decide) fun _ _ h => h)
    fun h2 =>
    have hng2 : ¬(2 < bp.unresLen ∧ bp.unresStack 2 + 3 ≤ bp.bFull ∧
        (bp.topSwapAct = 0 ∨
          (bp.unresStack 2 ≠ bp.topSwapDst ∧ bp.unresStack 2 ≠ bp.topSwapSrc))) :=
      fun hp => h2 (ite_eq_left hp)
    Memory.FramedTriple.call_eq
      (findPromoteCand_guard_ft hval hfr hrep (i := 3) (by omega) (by omega)) (Set.empty_subset _)
      (Memory.FramedTriple.ite
      (fun h3 => Memory.FramedTriple.pure (c := 0) ⟨by
        have h3' : 3 < bp.unresLen ∧ bp.unresStack 3 + 3 ≤ bp.bFull ∧
            (bp.topSwapAct = 0 ∨
              (bp.unresStack 3 ≠ bp.topSwapDst ∧ bp.unresStack 3 ≠ bp.topSwapSrc)) := by
          by_contra hc
          rw [ite_eq_right hc] at h3
          exact absurd h3 (by decide)
        rw [← findPromoteIdx_of_cases bp, ite_eq_right hg0, ite_eq_right hg1,
          ite_eq_right hng2, ite_eq_left h3'], rfl⟩)
      fun h3 => Memory.FramedTriple.pure (c := 0) ⟨by
        have hng3 : ¬(3 < bp.unresLen ∧ bp.unresStack 3 + 3 ≤ bp.bFull ∧
            (bp.topSwapAct = 0 ∨
              (bp.unresStack 3 ≠ bp.topSwapDst ∧ bp.unresStack 3 ≠ bp.topSwapSrc))) :=
          fun hp => h3 (ite_eq_left hp)
        rw [← findPromoteIdx_of_cases bp, ite_eq_right hg0, ite_eq_right hg1,
          ite_eq_right hng2, ite_eq_right hng3], rfl⟩))

private theorem findPromoteHdr_ft {w : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (_hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) :
    Memory.FramedTriple w s₀ (findPromoteHdrProg L) 5 ∅ fun r t =>
      r = (s₀.mem (L.hdrBase + 0) / L.K, (s₀.mem (L.hdrBase + 1),
        (s₀.mem (L.hdrBase + 4), (s₀.mem (L.hdrBase + 5), s₀.mem (L.hdrBase + 6))))) ∧
      t = s₀ := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold findPromoteHdrProg
  refine (show Memory.FramedTriple w s₀ _ (0 + 1 + 1 + 1 + 1 + 1) ∅ _ from ?_).mono
    (by decide) fun _ _ h => h
  exact Memory.FramedTriple.read_bind (by omega) (Memory.FramedTriple.read_bind (by omega)
    (Memory.FramedTriple.read_bind (by omega) (Memory.FramedTriple.read_bind (by omega)
    (Memory.FramedTriple.read_bind (by omega)
      (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl⟩)))))

private theorem findPromoteIdxProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (h5 : 5 ≤ bp.unresLen) :
    Memory.FramedTriple w s₀ (findPromoteIdxProg L) 13 ∅ fun r t =>
      r = bp.findPromoteIdx ∧ t = s₀ := by
  have hle : 5 ≤ L.maxBlks :=
    (h5.trans hcv.unresLen_le_bFull).trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)).le
  have hbf : s₀.mem (L.hdrBase + 0) / L.K = bp.bFull := by
    rw [hrep.hdr_nSide, ← hrep.K_eq, BlockPoolState.bFull]
  unfold findPromoteIdxProg findPromoteBodyProg
  refine (show Memory.FramedTriple w s₀ _ (5 + (2 + (2 + 4))) ∅ _ from
    ?_).mono (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq (findPromoteHdr_ft hval hfr) (Set.empty_subset _) ?_
  dsimp only
  rw [hbf, hrep.hdr_unresLen, hrep.hdr_topSwapAct, hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst]
  refine Memory.FramedTriple.call_eq
    (findPromoteCand_guard_ft hval hfr hrep (i := 0) (by omega) (by omega)) (Set.empty_subset _)
    (Memory.FramedTriple.ite
    (fun h0 => (Memory.FramedTriple.pure (c := 0) ⟨by
      have h0' : 0 < bp.unresLen ∧ bp.unresStack 0 + 3 ≤ bp.bFull ∧
          (bp.topSwapAct = 0 ∨
            (bp.unresStack 0 ≠ bp.topSwapDst ∧ bp.unresStack 0 ≠ bp.topSwapSrc)) := by
        by_contra hc
        rw [ite_eq_right hc] at h0
        exact absurd h0 (by decide)
      rw [← findPromoteIdx_of_cases bp, ite_eq_left h0'], rfl⟩).mono
      (c' := 2 + 4) (by decide) fun _ _ h => h)
    fun h0 =>
    have hng0 : ¬(0 < bp.unresLen ∧ bp.unresStack 0 + 3 ≤ bp.bFull ∧
        (bp.topSwapAct = 0 ∨
          (bp.unresStack 0 ≠ bp.topSwapDst ∧ bp.unresStack 0 ≠ bp.topSwapSrc))) :=
      fun hp => h0 (ite_eq_left hp)
    Memory.FramedTriple.call_eq
      (findPromoteCand_guard_ft hval hfr hrep (i := 1) (by omega) (by omega)) (Set.empty_subset _)
      (Memory.FramedTriple.ite
      (fun h1 => (Memory.FramedTriple.pure (c := 0) ⟨by
        have h1' : 1 < bp.unresLen ∧ bp.unresStack 1 + 3 ≤ bp.bFull ∧
            (bp.topSwapAct = 0 ∨
              (bp.unresStack 1 ≠ bp.topSwapDst ∧ bp.unresStack 1 ≠ bp.topSwapSrc)) := by
          by_contra hc
          rw [ite_eq_right hc] at h1
          exact absurd h1 (by decide)
        rw [← findPromoteIdx_of_cases bp, ite_eq_right hng0, ite_eq_left h1'], rfl⟩).mono
        (c' := 4) (by decide) fun _ _ h => h)
      fun h1 => findPromoteTail23_ft hval hfr hrep hcv h5 hng0 (fun hp => h1 (ite_eq_left hp))))

private theorem realizesBounded_findPromoteHdr :
    RealizesBounded .exact findPromoteHdrProg
      (WordEncoding.encode (α := BlockPoolLayout))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hval, hfr⟩ := h
    have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
    have hhf := hval.hfitRegs.1
    have := hval.bounds_for_omega
    have := Nat.div_le_self (s.mem (d.hdrBase + 0)) d.K
    have h0 := hmem.mem_fits (d.hdrBase + 0)
    have h1 := hmem.mem_fits (d.hdrBase + 1)
    have h4 := hmem.mem_fits (d.hdrBase + 4)
    have h5 := hmem.mem_fits (d.hdrBase + 5)
    have h6 := hmem.mem_fits (d.hdrBase + 6)
    unfold Fits at *
    omega

private theorem realizesBounded_findPromoteCand :
    RealizesBounded .exact findPromoteCandProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, (bFull, (_, (_, (_, (_, i)))))) _ =>
        L.Valid w ∧ 4 * i + 3 < 4 * L.maxBlks ∧ Fits w bFull)
      (fun _ _ => 0) := by
  have hbk := realizesBounded_rdBlkArr
  realize
  all_goals
    rcases d with ⟨L, ⟨bFull, ⟨ulen, ⟨tsAct, ⟨tsSrc, ⟨tsDst, i⟩⟩⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨hval, hi, hbf_fit⟩ := h
    have := hval.bounds_for_omega
    first
    | exact hval
    | exact hi
    | (unfold Fits at *
       omega)

private theorem realizesBounded_findPromoteTail23 :
    RealizesBounded .exact findPromoteTail23Prog
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, (bFull, _)) _ => L.Valid w ∧ 4 ≤ L.maxBlks ∧ Fits w bFull) (fun _ _ => 0) := by
  have hc := realizesBounded_findPromoteCand
  realize
  all_goals
    rcases d with ⟨L, ⟨bFull, ⟨ulen, ⟨tsAct, ⟨tsSrc, tsDst⟩⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨hval, h4, hbf_fit⟩ := h
    have h11 := lt_of_lt_of_le (by decide : 0 < 11) hval.eleven_le_w
    have : 4 < 2 ^ w := lt_of_lt_of_le (by decide : 4 < 2048) (Nat.pow_le_pow_right
      (by decide : 1 ≤ 2) hval.eleven_le_w)
    unfold Fits at *
    omega

private theorem realizesBounded_findPromoteBody :
    RealizesBounded .exact findPromoteBodyProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, (bFull, _)) _ => L.Valid w ∧ 4 ≤ L.maxBlks ∧ Fits w bFull) (fun _ _ => 0) := by
  have hc := realizesBounded_findPromoteCand
  have ht := realizesBounded_findPromoteTail23
  realize
  all_goals
    rcases d with ⟨L, ⟨bFull, ⟨ulen, ⟨tsAct, ⟨tsSrc, tsDst⟩⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨hval, h4, hbf_fit⟩ := h
    have h11 := lt_of_lt_of_le (by decide : 0 < 11) hval.eleven_le_w
    have : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt h11)
    unfold Fits at *
    omega

private def FindPromoteIdxMetaPre (w : ℕ) : BlockPoolLayout → Memory.State → Prop
  | L, s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ 5 ≤ bp.unresLen

private theorem findPromoteHdr_res {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s.frontier)
    (hrep : BlockPoolRep L bp s.mem) :
    Fits w ((Memory.spec 0).clientResult s (findPromoteHdrProg L)).1 := by
  have hhd := (framedTriple_iff_realization.mp (findPromoteHdr_ft hval hfr)).2.2.2.1
  exact hhd ▸ hrep.hdr_nSide ▸ ((Nat.div_le_self bp.nSide L.K).trans_lt
    (hrep.nSide_fits.trans_eq (by rw [hval.hwEq])))

private theorem realizesBounded_findPromoteIdx :
    RealizesBounded .exact findPromoteIdxProg
      (WordEncoding.encode (α := BlockPoolLayout))
      (WordEncoding.encode (α := ℕ)) FindPromoteIdxMetaPre (fun _ _ => 0) := by
  have hh := realizesBounded_findPromoteHdr
  have hb := realizesBounded_findPromoteBody
  realize
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, h5⟩ := h
    have hle : 5 ≤ d.maxBlks :=
      (h5.trans hcv.unresLen_le_bFull).trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)).le
    first
    | exact hval
    | exact hfr
    | omega
    | exact findPromoteHdr_res hval hfr hrep

private def maybeStartPromoteWritesProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (b, pAct)) => do
    wrBlkArrProg (L, (4 * pAct + 0, 2))
    wrBlkArrProg (L, (4 * pAct + 1, b))
    wrBktMetaProg (L, (L.bktStride * b + 4, pAct))
    wrBktMetaProg (L, (L.bktStride * b + 3, 1))

private def maybeStartPromoteProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let idx ← findPromoteIdxProg L
    let pAct ← rdBlkArrProg (L, 4 * idx + 3)
    unresRemoveAtProg (L, idx)
    maybeStartPromoteWritesProg (L, (b, pAct))

private theorem startJob_wrBlk2_ft {w b pAct : ℕ} {L : BlockPoolLayout}
    {s₆ : Memory.State} (hval : L.Valid w) (hw6 : Memory.WellFormed w s₆)
    (hfr6 : L.inFrontier s₆.frontier) (hb : b < L.M) (hP : pAct < L.maxBlks) :
    Memory.FramedTriple w s₆
      (do wrBlkArrProg (L, (4 * pAct, 2))
          wrBlkArrProg (L, (4 * pAct + 1, b)))
      8 L.blkReg fun r t =>
      r = () ∧ t.frontier = s₆.frontier ∧ Memory.WellFormed w t ∧
      L.rdBlkTag t.mem pAct = 2 ∧ L.rdBlkMeta1 t.mem pAct = b ∧
      (∀ Q < L.maxBlks, Q ≠ pAct → L.rdBlkTag t.mem Q = L.rdBlkTag s₆.mem Q ∧
        L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₆.mem Q) ∧
      (∀ Q < L.maxBlks, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₆.mem Q ∧
        L.rdUnresStack t.mem Q = L.rdUnresStack s₆.mem Q) := by
  have hpb := ptr_bounds hval
  have w5 := ft_wrBlk hval hw6 hfr6 (by omega : 4 * pAct < 4 * L.maxBlks)
    ((by decide : (2 : ℕ) < 3).trans_le hpb.1)
  refine (show Memory.FramedTriple w s₆ _ (4 + 4) L.blkReg _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call w5 le_rfl fun _ s₇ ⟨_, f₇, hw₇, b0, b0_ne⟩ _ => ?_
  have w6 := ft_wrBlk hval hw₇ (f₇ ▸ hfr6) (by omega : 4 * pAct + 1 < 4 * L.maxBlks)
    (hb.trans_le hpb.2.1)
  refine w6.weaken le_rfl fun _ t ⟨_, ft, hw, b1, b1_ne⟩ _ => ?_
  exact ⟨rfl, ft.trans f₇, hw, (b1_ne _ (by omega)).trans b0, b1,
    fun Q _ _ => ⟨(b1_ne _ (by omega)).trans (b0_ne _ (by omega)),
      (b1_ne _ (by omega)).trans (b0_ne _ (by omega))⟩,
    fun Q _ => ⟨(b1_ne _ (by omega)).trans (b0_ne _ (by omega)),
      (b1_ne _ (by omega)).trans (b0_ne _ (by omega))⟩⟩

private theorem maybeStartPromote_wrBkt2_ft {w b pAct : ℕ} {L : BlockPoolLayout}
    {t₃ : Memory.State} (hval : L.Valid w) (hw3 : Memory.WellFormed w t₃)
    (hfr3 : L.inFrontier t₃.frontier) (hb : b < L.M) (hP : pAct < L.maxBlks) :
    Memory.FramedTriple w t₃
      (do wrBktMetaProg (L, (L.bktStride * b + 4, pAct))
          wrBktMetaProg (L, (L.bktStride * b + 3, 1)))
      8 L.bktMetaReg fun r t =>
      r = () ∧ t.frontier = t₃.frontier ∧ Memory.WellFormed w t ∧
      L.rdBktMeta t.mem (L.bktStride * b + 3) = 1 ∧
      L.rdBktMeta t.mem (L.bktStride * b + 4) = pAct ∧
      (∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ (j ≠ 3 ∧ j ≠ 4)) →
        L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta t₃.mem (L.bktStride * b' + j)) ∧
      L.BktMetaOtherFrame t₃.mem t.mem := by
  have hpb := ptr_bounds hval
  have w3 := ft_wrBktMeta hval hw3 hfr3 (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 4)
    (by omega)) (hP.trans_le hpb.2.2.2.2.2.2.1)
  refine (show Memory.FramedTriple w t₃ _ (4 + 4) L.bktMetaReg _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call w3 le_rfl fun _ t₄ ⟨_, ft₄, hw₄, h3_eq, h3_ne⟩ _ => ?_
  have w4 := ft_wrBktMeta hval hw₄ (ft₄ ▸ hfr3) (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3)
    (by omega)) ((by decide : (1 : ℕ) < 3).trans_le hpb.1)
  refine w4.weaken le_rfl fun _ t ⟨_, ft, hw, h4_eq, h4_ne⟩ _ => ?_
  have hbmo := (bktMetaOtherFrame_of_bktMeta_slot hb (j := 4) (by omega)
    fun _ _ h => h3_ne _ h).trans (bktMetaOtherFrame_of_bktMeta_slot hb (j := 3) (by omega)
    fun _ _ h => h4_ne _ h)
  refine ⟨rfl, ft.trans ft₄, hw, h4_eq,
    (h4_ne _ (BlockPoolLayout.bktMeta_idx_inj hval (by omega) (by omega)
      (Or.inr (by omega)))).trans h3_eq,
    fun b' hb' j hj hne => ?_, hbmo⟩
  rw [h4_ne _ (BlockPoolLayout.bktMeta_idx_inj hval (by omega) hj (hne.imp id fun h => h.1)),
    h3_ne _ (BlockPoolLayout.bktMeta_idx_inj hval (by omega) hj (hne.imp id fun h => h.2))]

private theorem maybeStartPromote_writes_ft {w b pAct : ℕ} {L : BlockPoolLayout}
    {t₁ : Memory.State} (hval : L.Valid w) (hw1 : Memory.WellFormed w t₁)
    (hfr1 : L.inFrontier t₁.frontier) (hb : b < L.M) (hP : pAct < L.maxBlks) :
    Memory.FramedTriple w t₁ (maybeStartPromoteWritesProg (L, (b, pAct)))
      16 (L.blkReg ∪ L.bktMetaReg) fun r t =>
      r = () ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t ∧
      (∀ j < 8, t.mem (L.hdrBase + j) = t₁.mem (L.hdrBase + j)) ∧
      L.rdBlkTag t.mem pAct = 2 ∧
      (∀ Q < L.maxBlks, Q ≠ pAct → L.rdBlkTag t.mem Q = L.rdBlkTag t₁.mem Q) ∧
      L.rdBlkMeta1 t.mem pAct = b ∧
      (∀ Q < L.maxBlks, Q ≠ pAct → L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 t₁.mem Q) ∧
      (∀ Q < L.maxBlks, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 t₁.mem Q) ∧
      (∀ i < L.maxBlks, L.rdUnresStack t.mem i = L.rdUnresStack t₁.mem i) ∧
      L.rdBktMeta t.mem (L.bktStride * b + 3) = 1 ∧
      L.rdBktMeta t.mem (L.bktStride * b + 4) = pAct ∧
      (∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ (j ≠ 3 ∧ j ≠ 4)) →
        L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta t₁.mem (L.bktStride * b' + j)) ∧
      L.BktMetaOtherFrame t₁.mem t.mem := by
  have hd := hval.disj_pairs
  unfold maybeStartPromoteWritesProg
  dsimp only
  rw [← bind_assoc]
  refine (show Memory.FramedTriple w t₁ _ (8 + 8) (L.blkReg ∪ L.bktMetaReg) _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call (startJob_wrBlk2_ft hval hw1 hfr1 hb hP)
    Set.subset_union_left
    fun _ t₃ ⟨_, ft₃, hw₃, htg, hm1, hblk_o, hm2u⟩ hm13 => ?_
  have hfr3 : L.inFrontier t₃.frontier := ft₃ ▸ hfr1
  refine (maybeStartPromote_wrBkt2_ft hval hw₃ hfr3 hb hP).weaken Set.subset_union_right
    fun _ t ⟨_, ft, hw, hbm3, hbm4, hbm_o, hbmo⟩ hm3t => ?_
  have hbk3 : ∀ idx < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w t.mem idx =
      readPacked L.blkBase L.ptrBits L.w t₃.mem idx := fun idx hi =>
    rdPacked_eq_of_modifies_disj hval hfr3 L.reg_sub_fp.2.2.2.2.1 hd.2.1.2.2.1 hi hm3t
  have hbm1 : ∀ idx < L.bktStride * L.M, L.rdBktMeta t₃.mem idx = L.rdBktMeta t₁.mem idx :=
    fun idx hi => rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.1
      hd.2.1.2.2.1.symm hi hm13
  have hh : ∀ j < 8, t.mem (L.hdrBase + j) = t₁.mem (L.hdrBase + j) := fun j hj =>
    (hdr_eq_of_modifies_disj hfr3 hj hd.1.1.symm hm3t).trans
      (hdr_eq_of_modifies_disj hfr1 hj hd.1.2.2.2.1.symm hm13)
  have hbmo1 := (BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr1
    hd.2.1.2.2.1.symm hm13).trans hbmo
  refine ⟨rfl, ft.trans ft₃, hw, hh, (hbk3 _ (by omega)).trans htg,
    fun Q hQ hQp => (hbk3 _ (by omega)).trans (hblk_o Q hQ hQp).1, (hbk3 _ (by omega)).trans hm1,
    fun Q hQ hQp => (hbk3 _ (by omega)).trans (hblk_o Q hQ hQp).2,
    fun Q hQ => (hbk3 _ (by omega)).trans (hm2u Q hQ).1,
    fun i hi => (hbk3 _ (by omega)).trans (hm2u i hi).2, hbm3, hbm4, fun b' hb' j hj hne =>
    (hbm_o b' hb' j hj hne).trans (hbm1 _ (BlockPoolLayout.bktMeta_idx_lt hval hb' hj)), hbmo1⟩

private theorem maybeStartPromote_rep_tb {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (h5 : 5 ≤ bp.unresLen)
    (hmod1 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₀ t₁) (ft₁ : t₁.frontier = s₀.frontier)
    (hmod2 : Memory.Modifies (L.blkReg ∪ L.bktMetaReg) t₁ t) :
    let bp' := BlockPoolState.maybeStartPromoteState bp b
    ∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P) := by
  dsimp only
  intro P hP ht
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier t₁.frontier := ft₁ ▸ hfr
  set pAct := bp.unresStack bp.findPromoteIdx
  have hidx := hcv.findPromoteIdx_spec h5
  have hP_tag0 : bp.blkTag pAct = 0 := (hcv.unres_fwd _ hidx.2.1).2.1
  have htb_old : bp.blkTag P = 0 ∨ bp.blkTag P = 2 := by
    by_cases hPe : P = pAct
    · exact Or.inl (hPe ▸ hP_tag0)
    · have htg_eq : (BlockPoolState.maybeStartPromoteState bp b).blkTag P = bp.blkTag P := by
        dsimp only [BlockPoolState.maybeStartPromoteState]
        rw [Function.update_of_ne hPe]
        rfl
      exact htg_eq ▸ ht
  have htb_lt : bp.blkMeta2 P < 8 * L.M :=
    (hcv.tbAlloc.tb_fwd P hP htb_old).1.trans_le (hrep.M_eq ▸ hcv.tbAlloc.tbHighWater_le_max)
  have hid := BlockPoolLayout.tb_idx_lt htb_lt
  have e2 := rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
    (Disjoint.union_left hd.2.2.2.1.1.symm hd.2.1.2.1) hid.2 hmod2
  have e1 := rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1
    (Disjoint.union_left hd.1.2.2.1 hd.2.2.2.1.1.symm) hid.2 hmod1
  exact e2.trans (e1.trans (hrep.tbPhysBlk P hP htb_old))

private theorem maybeStartPromote_rep_blkMeta1 {b P : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t₁ t : Memory.State} (hrep : BlockPoolRep L bp s₀.mem)
    (hPlt : P < bp.bFull)
    (hm1₁ : L.rdBlkMeta1 t₁.mem P =
      if bp.findPromoteIdx < bp.unresLen - 1 ∧ P = bp.unresStack (bp.unresLen - 1) then
        bp.findPromoteIdx
      else L.rdBlkMeta1 s₀.mem P)
    (hm1_p : L.rdBlkMeta1 t.mem (bp.unresStack bp.findPromoteIdx) = b)
    (hm1_o : P ≠ bp.unresStack bp.findPromoteIdx → L.rdBlkMeta1 t.mem P = L.rdBlkMeta1 t₁.mem P) :
    L.rdBlkMeta1 t.mem P = (BlockPoolState.maybeStartPromoteState bp b).blkMeta1 P := by
  by_cases hPe : P = bp.unresStack bp.findPromoteIdx
  · dsimp only [BlockPoolState.maybeStartPromoteState]
    rw [hPe, hm1_p, Function.update_self]
  · rw [hm1_o hPe, hm1₁, hrep.blkMeta1 P hPlt]
    dsimp only [BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt]
    rw [Function.update_of_ne hPe]
    by_cases hlt : bp.findPromoteIdx < bp.unresLen - 1
    · by_cases hPl : P = bp.unresStack (bp.unresLen - 1)
      · subst hPl
        simp [hlt]
      · simp [hlt, hPl]
    · simp [hlt]

private theorem maybeStartPromote_rep_blk {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (h5 : 5 ≤ bp.unresLen)
    (hmod1 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₀ t₁) (ft₁ : t₁.frontier = s₀.frontier)
    (hmod2 : Memory.Modifies (L.blkReg ∪ L.bktMetaReg) t₁ t)
    (hu_eq : L.rdUnresStack t₁.mem bp.findPromoteIdx = bp.unresStack (bp.unresLen - 1))
    (hu_ne : ∀ i < L.maxBlks, i ≠ bp.findPromoteIdx →
      L.rdUnresStack t₁.mem i = L.rdUnresStack s₀.mem i)
    (htg₁ : ∀ Q < L.maxBlks, L.rdBlkTag t₁.mem Q = L.rdBlkTag s₀.mem Q ∧
      L.rdBlkMeta2 t₁.mem Q = L.rdBlkMeta2 s₀.mem Q)
    (hm1₁ : ∀ Q < L.maxBlks, L.rdBlkMeta1 t₁.mem Q =
      if bp.findPromoteIdx < bp.unresLen - 1 ∧ Q = bp.unresStack (bp.unresLen - 1) then
        bp.findPromoteIdx
      else L.rdBlkMeta1 s₀.mem Q)
    (htg_p : L.rdBlkTag t.mem (bp.unresStack bp.findPromoteIdx) = 2)
    (htg_o : ∀ Q < L.maxBlks, Q ≠ bp.unresStack bp.findPromoteIdx →
      L.rdBlkTag t.mem Q = L.rdBlkTag t₁.mem Q)
    (hm1_p : L.rdBlkMeta1 t.mem (bp.unresStack bp.findPromoteIdx) = b)
    (hm1_o : ∀ Q < L.maxBlks, Q ≠ bp.unresStack bp.findPromoteIdx →
      L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 t₁.mem Q)
    (hm2_o : ∀ Q < L.maxBlks, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 t₁.mem Q)
    (hu_t : ∀ i < L.maxBlks, L.rdUnresStack t.mem i = L.rdUnresStack t₁.mem i) :
    let bp' := BlockPoolState.maybeStartPromoteState bp b
    (∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P ∧
      (P < bp'.bFull → L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P) ∧
      L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t.mem i = bp'.unresStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  set idx := bp.findPromoteIdx
  set pAct := bp.unresStack idx
  have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  refine ⟨fun P hP => ?_, fun i hi => ?_,
    maybeStartPromote_rep_tb hval hfr hrep hcv h5 hmod1 ft₁ hmod2⟩
  · have hPm : P < L.maxBlks := hP.trans_lt hbf_lt
    refine ⟨?_, fun hPlt => maybeStartPromote_rep_blkMeta1 hrep hPlt (hm1₁ P hPm) hm1_p
      (hm1_o P hPm), ?_⟩
    · by_cases hPe : P = pAct
      · dsimp only [BlockPoolState.maybeStartPromoteState]
        rw [hPe, htg_p, Function.update_self]
      · rw [htg_o P hPm hPe, (htg₁ P hPm).1, hrep.blkTag P hP]
        exact (Function.update_of_ne hPe ..).symm
    · rw [hm2_o P hPm, (htg₁ P hPm).2, hrep.blkMeta2 P hP]
      rfl
  · dsimp only [BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt] at hi
    have him : i < L.maxBlks := hi.trans_le ((Nat.sub_le _ _).trans
      (hcv.unresLen_le_bFull.trans hbf_lt.le))
    rw [hu_t i him]
    by_cases hie : i = idx
    · dsimp only [BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt]
      rw [hie, hu_eq, Function.update_self]
    · rw [hu_ne i him hie, hrep.unresStack i (by omega)]
      exact (Function.update_of_ne hie ..).symm

private theorem maybeStartPromote_rep_bkt {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M) (hc0 : bp.actCode b = 0)
    (h5 : 5 ≤ bp.unresLen)
    (hmod1 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₀ t₁) (ft₁ : t₁.frontier = s₀.frontier)
    (hmod2 : Memory.Modifies (L.blkReg ∪ L.bktMetaReg) t₁ t)
    (hbm_3 : L.rdBktMeta t.mem (L.bktStride * b + 3) = 1)
    (hbm_4 : L.rdBktMeta t.mem (L.bktStride * b + 4) = bp.unresStack bp.findPromoteIdx)
    (hbm_all : ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ (j ≠ 3 ∧ j ≠ 4)) →
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₀.mem (L.bktStride * b' + j)) :
    let bp' := BlockPoolState.maybeStartPromoteState bp b
    ∀ b' < L.M, let s := L.bktStride * b'
      L.rdBktMeta t.mem (s + 0) = bp'.q b' ∧ L.rdBktMeta t.mem (s + 1) = bp'.r b' ∧
      L.rdBktMeta t.mem (s + 2) = bp'.head b' ∧ L.rdBktMeta t.mem (s + 3) = bp'.actCode b' ∧
      (bp'.actCode b' ≠ 0 → L.rdBktMeta t.mem (s + 4) = bp'.actBlk b') ∧
      (∀ vp < bp'.q b', L.rdSlabOf t.mem b' vp = bp'.slabOf b' vp) ∧
      (∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
        L.rdTailRing t.mem b' ((bp'.head b' + k) % (6 * L.K)) =
          bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K))) := by
  dsimp only
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier t₁.frontier := ft₁ ▸ hfr
  have hcv_m := (hcv.maybeStartPromote_frame hc0 h5).2.2.2.2.2.2.2.2
  intro b' hb'
  have hm_s := fun {idx : ℕ} (hi : idx < L.M * L.maxSlabs) =>
    (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.1
      (Disjoint.union_left hd.2.2.1.2.1.symm hd.2.1.1) hi hmod2).trans
    (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.1
      (Disjoint.union_left hd.1.2.1 hd.2.2.1.2.1.symm) hi hmod1)
  have hm_t := fun {idx : ℕ} (hi : idx < L.tailRingCap) =>
    (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
      (Disjoint.union_left hd.2.2.2.1.1.symm hd.2.1.2.1) hi hmod2).trans
    (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1
      (Disjoint.union_left hd.1.2.2.1 hd.2.2.2.1.1.symm) hi hmod1)
  refine ⟨(hbm_all b' hb' 0 (by omega) (Or.inr ⟨by decide, by decide⟩)).trans (hrep.bkt_q b' hb'),
    (hbm_all b' hb' 1 (by omega) (Or.inr ⟨by decide, by decide⟩)).trans (hrep.bkt_r b' hb'),
    (hbm_all b' hb' 2 (by omega) (Or.inr ⟨by decide, by decide⟩)).trans (hrep.bkt_head b' hb'),
    ?_, fun hne => ?_,
    fun vp hvp => (hm_s (BlockPoolLayout.slabOf_idx_lt hb'
      (hrep.maxSlabs_eq ▸ hvp.trans_le (hcv.bkt_bounds b' (hrep.M_eq ▸ hb')).1))).trans
      (hrep.bkt_slabOf b' hb' vp hvp),
    fun k hge hlt => (hm_t (BlockPoolLayout.tailRing_idx_lt hb'
      (Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)))).trans
      (hrep.bkt_tailRing b' hb' k (hcv_m b' ▸ hge) hlt)⟩
  · by_cases hbb : b' = b
    · subst hbb
      dsimp only [BlockPoolState.maybeStartPromoteState]
      rw [hbm_3, Function.update_self]
    · rw [hbm_all b' hb' 3 (by omega) (Or.inl hbb), hrep.bkt_actCode b' hb']
      exact (Function.update_of_ne hbb ..).symm
  · by_cases hbb : b' = b
    · subst hbb
      dsimp only [BlockPoolState.maybeStartPromoteState]
      rw [hbm_4, Function.update_self]
    · rw [hbm_all b' hb' 4 (by omega) (Or.inl hbb),
        hrep.bkt_actBlk b' hb' (fun hz => hne ((Function.update_of_ne hbb ..).trans hz))]
      exact (Function.update_of_ne hbb ..).symm

private theorem maybeStartPromote_rep_tail_ftb {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t₁ t : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hc0 : bp.actCode b = 0) (h5 : 5 ≤ bp.unresLen)
    (hmod1 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₀ t₁) (ft₁ : t₁.frontier = s₀.frontier)
    (hmod2 : Memory.Modifies (L.blkReg ∪ L.bktMetaReg) t₁ t) :
    let bp' := BlockPoolState.maybeStartPromoteState bp b
    (∀ i < bp'.freeTbTop, L.rdFreeTbStack t.mem i = bp'.freeTbStack i) ∧
    (∀ ti, bp'.LiveTail ti →
      L.rdTailOwnerBkt t.mem ti = bp'.tailOwnerBkt ti ∧
      L.rdTailOwnerRing t.mem ti = bp'.tailOwnerRing ti) := by
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier t₁.frontier := ft₁ ▸ hfr
  have hcv_m := (hcv.maybeStartPromote_frame hc0 h5).2.2.2.2.2.2.2.2
  refine ⟨fun i hi => ?_, fun ti ⟨b', hb', k, hge, hlt, htr⟩ => ?_⟩
  · have hi8 : i < 8 * L.M := hi.trans_le (hrep.M_eq ▸ hcv.freeTbTop_le_max)
    have ht1 := rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1
      (Disjoint.union_left hd.1.2.2.1 hd.2.2.2.1.1.symm)
      (BlockPoolLayout.tb_idx_lt hi8).1 hmod1
    have ht2 := rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
      (Disjoint.union_left hd.2.2.2.1.1.symm hd.2.1.2.1)
      (BlockPoolLayout.tb_idx_lt hi8).1 hmod2
    exact ht2.trans (ht1.trans (hrep.freeTbStack i hi))
  · have hlive : bp.LiveTail ti := ⟨b', hb', k, (hcv_m b') ▸ hge, hlt, htr⟩
    have hti := (hcv.liveTail_lt hlive).trans_eq (by rw [hrep.M_eq, hrep.K_eq])
    have h16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
    have ho1 := fun (c : ℕ) (hc : c < 16 * L.M * L.K) =>
      rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.2
        (Disjoint.union_left hd.1.2.2.2.2 hd.2.2.2.2) hc hmod1
    have ho2 := fun (c : ℕ) (hc : c < 16 * L.M * L.K) =>
      rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.2.2
        (Disjoint.union_left hd.2.2.2.2 hd.2.1.2.2.2) hc hmod2
    exact ⟨(ho2 _ (by omega)).trans ((ho1 _ (by omega)).trans (hrep.tailOwnerBkt ti hlive)),
      (ho2 _ (by omega)).trans ((ho1 _ (by omega)).trans (hrep.tailOwnerRing ti hlive))⟩

private theorem maybeStartPromote_rep_hdr {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hrep : BlockPoolRep L bp s₀.mem)
    (hh_len : t₁.mem (L.hdrBase + 1) = bp.unresLen - 1)
    (hh1_o : ∀ j < 8, j ≠ 1 → t₁.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j))
    (hh2 : ∀ j < 8, t.mem (L.hdrBase + j) = t₁.mem (L.hdrBase + j)) :
    let bp' := BlockPoolState.maybeStartPromoteState bp b
    t.mem (L.hdrBase + 0) = bp'.nSide ∧ t.mem (L.hdrBase + 1) = bp'.unresLen ∧
    t.mem (L.hdrBase + 2) = bp'.tbHighWater ∧ t.mem (L.hdrBase + 3) = bp'.freeTbTop ∧
    t.mem (L.hdrBase + 4) = bp'.topSwapAct ∧ t.mem (L.hdrBase + 5) = bp'.topSwapSrc ∧
    t.mem (L.hdrBase + 6) = bp'.topSwapDst ∧ t.mem (L.hdrBase + 7) = bp'.topSwapCur :=
  ⟨(hh2 0 (by omega)).trans ((hh1_o 0 (by omega) (by decide)).trans hrep.hdr_nSide),
   (hh2 1 (by omega)).trans hh_len,
   (hh2 2 (by omega)).trans ((hh1_o 2 (by omega) (by decide)).trans hrep.hdr_tbHighWater),
   (hh2 3 (by omega)).trans ((hh1_o 3 (by omega) (by decide)).trans hrep.hdr_freeTbTop),
   (hh2 4 (by omega)).trans ((hh1_o 4 (by omega) (by decide)).trans hrep.hdr_topSwapAct),
   (hh2 5 (by omega)).trans ((hh1_o 5 (by omega) (by decide)).trans hrep.hdr_topSwapSrc),
   (hh2 6 (by omega)).trans ((hh1_o 6 (by omega) (by decide)).trans hrep.hdr_topSwapDst),
   (hh2 7 (by omega)).trans ((hh1_o 7 (by omega) (by decide)).trans hrep.hdr_topSwapCur)⟩

private theorem maybeStartPromote_rep_full {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M) (hc0 : bp.actCode b = 0)
    (h5 : 5 ≤ bp.unresLen) (hm1 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₀ t₁)
    (ft₁ : t₁.frontier = s₀.frontier) (hm2 : Memory.Modifies (L.blkReg ∪ L.bktMetaReg) t₁ t)
    (hh : t.mem (L.hdrBase + 0) = (BlockPoolState.maybeStartPromoteState bp b).nSide ∧
      t.mem (L.hdrBase + 1) = (BlockPoolState.maybeStartPromoteState bp b).unresLen ∧
      t.mem (L.hdrBase + 2) = (BlockPoolState.maybeStartPromoteState bp b).tbHighWater ∧
      t.mem (L.hdrBase + 3) = (BlockPoolState.maybeStartPromoteState bp b).freeTbTop ∧
      t.mem (L.hdrBase + 4) = (BlockPoolState.maybeStartPromoteState bp b).topSwapAct ∧
      t.mem (L.hdrBase + 5) = (BlockPoolState.maybeStartPromoteState bp b).topSwapSrc ∧
      t.mem (L.hdrBase + 6) = (BlockPoolState.maybeStartPromoteState bp b).topSwapDst ∧
      t.mem (L.hdrBase + 7) = (BlockPoolState.maybeStartPromoteState bp b).topSwapCur)
    (hbm_3 : L.rdBktMeta t.mem (L.bktStride * b + 3) = 1)
    (hbm_4 : L.rdBktMeta t.mem (L.bktStride * b + 4) = bp.unresStack bp.findPromoteIdx)
    (hbm_o : ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ (j ≠ 3 ∧ j ≠ 4)) →
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta t₁.mem (L.bktStride * b' + j))
    (hrb : (∀ P ≤ (BlockPoolState.maybeStartPromoteState bp b).bFull,
      L.rdBlkTag t.mem P = (BlockPoolState.maybeStartPromoteState bp b).blkTag P ∧
      (P < (BlockPoolState.maybeStartPromoteState bp b).bFull →
        L.rdBlkMeta1 t.mem P = (BlockPoolState.maybeStartPromoteState bp b).blkMeta1 P) ∧
      L.rdBlkMeta2 t.mem P = (BlockPoolState.maybeStartPromoteState bp b).blkMeta2 P) ∧
      (∀ i < (BlockPoolState.maybeStartPromoteState bp b).unresLen,
        L.rdUnresStack t.mem i = (BlockPoolState.maybeStartPromoteState bp b).unresStack i) ∧
      (∀ P ≤ (BlockPoolState.maybeStartPromoteState bp b).bFull,
        ((BlockPoolState.maybeStartPromoteState bp b).blkTag P = 0 ∨
          (BlockPoolState.maybeStartPromoteState bp b).blkTag P = 2) →
        L.rdTbPhysBlk t.mem ((BlockPoolState.maybeStartPromoteState bp b).blkMeta2 P) =
          (BlockPoolState.maybeStartPromoteState bp b).tbPhysBlk
            ((BlockPoolState.maybeStartPromoteState bp b).blkMeta2 P))) :
    BlockPoolRep L (BlockPoolState.maybeStartPromoteState bp b) t.mem := by
  have hd := hval.disj_pairs
  have hbm1 : ∀ b' < L.M, ∀ j < 5,
      L.rdBktMeta t₁.mem (L.bktStride * b' + j) = L.rdBktMeta s₀.mem (L.bktStride * b' + j) :=
    fun b' hb' j hj => rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.1
      (Disjoint.union_left hd.1.1 hd.2.1.2.2.1.symm)
      (BlockPoolLayout.bktMeta_idx_lt hval hb' hj) hm1
  have hbm_all : ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ (j ≠ 3 ∧ j ≠ 4)) →
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₀.mem (L.bktStride * b' + j) :=
    fun b' hb' j hj ho => (hbm_o b' hb' j hj ho).trans (hbm1 b' hb' j hj)
  have hbkt := maybeStartPromote_rep_bkt hval hfr hrep hcv hb hc0 h5 hm1 ft₁ hm2 hbm_3 hbm_4 hbm_all
  have htf := maybeStartPromote_rep_tail_ftb hval hfr hrep hcv hc0 h5 hm1 ft₁ hm2
  exact
    { M_eq := hrep.M_eq, K_eq := hrep.K_eq, maxSlabs_eq := hrep.maxSlabs_eq
      nSide_lt := hrep.nSide_lt, nSide_fits := hrep.nSide_fits, hdr_nSide := hh.1
      hdr_unresLen := hh.2.1, hdr_tbHighWater := hh.2.2.1, hdr_freeTbTop := hh.2.2.2.1
      hdr_topSwapAct := hh.2.2.2.2.1, hdr_topSwapSrc := hh.2.2.2.2.2.1
      hdr_topSwapDst := hh.2.2.2.2.2.2.1, hdr_topSwapCur := hh.2.2.2.2.2.2.2
      bkt_q := fun b' hb' => (hbkt b' hb').1, bkt_r := fun b' hb' => (hbkt b' hb').2.1
      bkt_head := fun b' hb' => (hbkt b' hb').2.2.1
      bkt_actCode := fun b' hb' => (hbkt b' hb').2.2.2.1
      bkt_actBlk := fun b' hb' => (hbkt b' hb').2.2.2.2.1
      bkt_slabOf := fun b' hb' => (hbkt b' hb').2.2.2.2.2.1
      bkt_tailRing := fun b' hb' => (hbkt b' hb').2.2.2.2.2.2
      blkTag := fun P hP => (hrb.1 P hP).1, blkMeta1 := fun P hP => (hrb.1 P hP.le).2.1 hP
      blkMeta2 := fun P hP => (hrb.1 P hP).2.2, unresStack := hrb.2.1, freeTbStack := htf.1
      tbPhysBlk := hrb.2.2, tailOwnerBkt := fun ti hl => (htf.2 ti hl).1
      tailOwnerRing := fun ti hl => (htf.2 ti hl).2 }

private theorem maybeStartPromoteProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b = 0) (h5 : 5 ≤ bp.unresLen) :
    Memory.FramedTriple w s₀ (maybeStartPromoteProg (L, b)) 45 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (BlockPoolState.maybeStartPromoteState bp b) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hidx := hcv.findPromoteIdx_spec h5
  have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hule : bp.unresLen ≤ L.maxBlks := hcv.unresLen_le_bFull.trans hbf_lt.le
  have hp_lt : bp.unresStack bp.findPromoteIdx < L.maxBlks :=
    (hcv.unres_fwd _ hidx.2.1).1.trans hbf_lt
  have hpl_lt : bp.unresStack (bp.unresLen - 1) < L.maxBlks :=
    (hcv.unres_fwd _ (by omega)).1.trans hbf_lt
  unfold maybeStartPromoteProg
  refine (show Memory.FramedTriple w s₀ _ (13 + (2 + (14 + 16))) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq (findPromoteIdxProg_framedTriple hval hfr hrep hcv h5)
    (Set.empty_subset _) ?_
  refine Memory.FramedTriple.call_eq (ft_rdBlk hval hfr (by omega :
    4 * bp.findPromoteIdx + 3 < 4 * L.maxBlks)) (Set.empty_subset _) ?_
  have hu_s : readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * bp.findPromoteIdx + 3) =
      bp.unresStack bp.findPromoteIdx := hrep.unresStack bp.findPromoteIdx hidx.2.1
  rw [hu_s]
  have hur := unresRemoveAtProg_framedTriple hval hwf hfr (hrep.hdr_unresLen ▸ by omega)
    (hrep.hdr_unresLen ▸ hule) (hrep.hdr_unresLen ▸ hidx.2.1)
    (by
      rw [hrep.hdr_unresLen, hrep.unresStack _ (by omega)]
      exact hpl_lt)
  refine Memory.FramedTriple.call hur (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1)
    fun _ t₁ ⟨_, ft₁, hw₁, hu_l, hh1_o, htg₁, hu_eq, hu_ne, hm1₁⟩ hm1 => ?_
  have hfr1 : L.inFrontier t₁.frontier := ft₁ ▸ hfr
  refine (maybeStartPromote_writes_ft hval hw₁ hfr1 hb hp_lt).weaken
    (Set.union_subset L.reg_sub_fp.2.2.2.2.1 L.reg_sub_fp.2.1)
    fun _ t ⟨_, ft, hw, hh2, htg_p, htg_o, hm1_p, hm1_o, hm2_o, hu_t, hbm3, hbm4, hbm_o, hbmo2⟩
      hm2 => ?_
  rw [hrep.hdr_unresLen] at hu_l hu_eq hm1₁
  rw [hrep.unresStack _ (by omega)] at hu_eq hm1₁
  have hrb := maybeStartPromote_rep_blk hval hfr hrep hcv h5 hm1 ft₁ hm2 hu_eq hu_ne htg₁ hm1₁
    htg_p htg_o hm1_p hm1_o hm2_o hu_t
  have hrep' := maybeStartPromote_rep_full hval hfr hrep hcv hb hc0 h5 hm1 ft₁ hm2
    (maybeStartPromote_rep_hdr hrep hu_l hh1_o hh2) hbm3 hbm4 hbm_o hrb
  have hbmo1 := BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr
    (Disjoint.union_left hval.disj_pairs.1.1 hval.disj_pairs.2.1.2.2.1.symm) hm1
  exact ⟨rfl, ft.trans ft₁, hw, hrep', hbmo1.trans hbmo2⟩

private def MaybeStartPromoteMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ b < L.M ∧ bp.actCode b = 0 ∧ 5 ≤ bp.unresLen

private theorem realizesBounded_maybeStartPromoteWrites :
    RealizesBounded .exact maybeStartPromoteWritesProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, pAct)) _ => L.Valid w ∧ b < L.M ∧ pAct < L.maxBlks) (fun _ _ => 0) := by
  have hbk_w := realizesBounded_wrBlkArr
  have hbm_w := realizesBounded_wrBktMeta
  realize
  all_goals
    rcases d with ⟨L, ⟨b, pAct⟩⟩
    dsimp only at *
    obtain ⟨hval, hb, hP⟩ := h
    have := hval.bounds_for_omega
    have := ptr_bounds hval
    first
    | exact hval
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 4) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 4) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 3) (by omega)
    | (unfold Fits at *
       omega)

private theorem realizesBounded_maybeStartPromote :
    RealizesBounded .exact maybeStartPromoteProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := Unit)) MaybeStartPromoteMetaPre (fun _ _ => 0) := by
  have hfp := realizesBounded_findPromoteIdx
  have hbk_r := realizesBounded_rdBlkArr
  have hur := realizesBounded_unresRemoveAt
  have hwr := realizesBounded_maybeStartPromoteWrites
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc0, h5⟩ := h
  all_goals first
    | exact ⟨bp, hval, hfr, hrep, hcv, h5⟩
    | exact hval
    | exact hb
    | (have hfp := (framedTriple_iff_realization.mp
         (findPromoteIdxProg_framedTriple hval hfr hrep hcv h5)).2.2.2
       have hidx := hcv.findPromoteIdx_spec h5
       have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
       have hule : bp.unresLen ≤ L.maxBlks := hcv.unresLen_le_bFull.trans hbf_lt.le
       have hp_lt : bp.unresStack bp.findPromoteIdx < L.maxBlks :=
         (hcv.unres_fwd _ hidx.2.1).1.trans hbf_lt
       have hpl_lt : bp.unresStack (bp.unresLen - 1) < L.maxBlks :=
         (hcv.unres_fwd _ (by omega)).1.trans hbf_lt
       have := hval.bounds_for_omega
       repeat
         first
         | rw [hfp.2]
         | rw [clientState_rdBlkArrProg]
         | rw [clientResult_rdBlkArrProg]
         | rw [hfp.1]
         | rw [hrep.hdr_unresLen]
       first
       | exact hfr
       | exact hule
       | exact hidx.2.1
       | (rw [hrep.unresStack _ (by omega)]
          exact hpl_lt)
       | (change L.rdUnresStack s.mem bp.findPromoteIdx < L.maxBlks
          rw [hrep.unresStack _ hidx.2.1]
          exact hp_lt)
       | (unfold Fits at *
          omega))

private def maybeStartDemoteReadProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × (ℕ × ℕ)))
  | (L, b) => do
    let q_b ← rdBktMetaProg (L, L.bktStride * b + 0)
    let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
    let hd_b ← rdBktMetaProg (L, L.bktStride * b + 2)
    let pAct ← rdSlabOfIdxProg (L, b * L.maxSlabs + (q_b - 1))
    pure (q_b, (r_b, (hd_b, pAct)))

private def maybeStartDemoteWrBkt5Prog :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog Unit
  | (L, (b, (q_b, (r_b, (hd_b, pAct))))) => do
    wrBktMetaProg (L, (L.bktStride * b + 0, q_b - 1))
    wrBktMetaProg (L, (L.bktStride * b + 1, r_b + L.K))
    wrBktMetaProg (L, (L.bktStride * b + 2, (hd_b + 5 * L.K) % (6 * L.K)))
    wrBktMetaProg (L, (L.bktStride * b + 4, pAct))
    wrBktMetaProg (L, (L.bktStride * b + 3, 2 * L.K))

private def maybeStartDemoteWritesProg :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog Unit
  | (L, (b, (q_b, (r_b, (hd_b, pAct))))) => do
    maybeStartDemoteWrBkt5Prog (L, (b, (q_b, (r_b, (hd_b, pAct)))))
    wrBlkArrProg (L, (4 * pAct, 2))
    wrBlkArrProg (L, (4 * pAct + 1, b))

private def maybeStartDemoteProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let st ← maybeStartDemoteReadProg (L, b)
    allocTbForProg (L, st.2.2.2)
    maybeStartDemoteWritesProg (L, (b, st))

private theorem maybeStartDemote_wrBkt3_ft {w b q_b r_b hd_b : ℕ} {L : BlockPoolLayout}
    {t₁ : Memory.State} (hval : L.Valid w) (hw1 : Memory.WellFormed w t₁)
    (hfr1 : L.inFrontier t₁.frontier) (hb : b < L.M)
    (hq : q_b - 1 < 2 ^ L.ptrBits) (hr : r_b + L.K < 2 ^ L.ptrBits) :
    Memory.FramedTriple w t₁
      (do wrBktMetaProg (L, (L.bktStride * b + 0, q_b - 1))
          wrBktMetaProg (L, (L.bktStride * b + 1, r_b + L.K))
          wrBktMetaProg (L, (L.bktStride * b + 2, (hd_b + 5 * L.K) % (6 * L.K))))
      12 L.bktMetaReg fun r t =>
      r = () ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t ∧
      L.rdBktMeta t.mem (L.bktStride * b + 0) = q_b - 1 ∧
      L.rdBktMeta t.mem (L.bktStride * b + 1) = r_b + L.K ∧
      L.rdBktMeta t.mem (L.bktStride * b + 2) = (hd_b + 5 * L.K) % (6 * L.K) ∧
      (∀ b' < L.M, ∀ j < 5, b' ≠ b →
        L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta t₁.mem (L.bktStride * b' + j)) ∧
      L.BktMetaOtherFrame t₁.mem t.mem := by
  have hpb := ptr_bounds hval
  have := hval.hK
  have w0 := ft_wrBktMeta hval hw1 hfr1 (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0)
    (by omega)) hq
  refine (show Memory.FramedTriple w t₁ _ (4 + (4 + 4)) L.bktMetaReg _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call w0 le_rfl fun _ s₂ ⟨_, f₂, hw₂, a0, a0_ne⟩ _ => ?_
  have hf₂ : L.inFrontier s₂.frontier := f₂ ▸ hfr1
  have w1 := ft_wrBktMeta hval hw₂ hf₂ (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1)
    (by omega)) hr
  refine Memory.FramedTriple.call w1 le_rfl fun _ s₃ ⟨_, f₃, hw₃, a1, a1_ne⟩ _ => ?_
  have hf₃ : L.inFrontier s₃.frontier := f₃ ▸ hf₂
  have w2 := ft_wrBktMeta hval hw₃ hf₃
    (val := (hd_b + 5 * L.K) % (6 * L.K))
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega))
    ((Nat.mod_lt _ (by omega : 0 < 6 * L.K)).trans_le hpb.2.2.1)
  refine w2.weaken le_rfl fun _ t ⟨_, ft, hw, a2, a2_ne⟩ _ => ?_
  have inj := fun {j j' : ℕ} (hj : j < 5) (hj' : j' < 5) (hne : j ≠ j') =>
    BlockPoolLayout.bktMeta_idx_inj (b := b) (b' := b) hval hj hj' (Or.inr hne.symm)
  have inj_b := fun {b' j' j : ℕ} (hj' : j' < 5) (hj : j < 5) (hbne : b' ≠ b) =>
    BlockPoolLayout.bktMeta_idx_inj (b := b) (b' := b') hval hj hj' (Or.inl hbne)
  have hbmo := ((bktMetaOtherFrame_of_bktMeta_slot hb (j := 0) (by omega)
    fun _ _ h => a0_ne _ h).trans (bktMetaOtherFrame_of_bktMeta_slot hb (j := 1) (by omega)
    fun _ _ h => a1_ne _ h)).trans (bktMetaOtherFrame_of_bktMeta_slot hb (j := 2) (by omega)
    fun _ _ h => a2_ne _ h)
  exact ⟨rfl, ft.trans (f₃.trans f₂), hw,
    (a2_ne _ (inj (by omega) (by omega) (by decide))).trans
      ((a1_ne _ (inj (by omega) (by omega) (by decide))).trans a0),
    (a2_ne _ (inj (by omega) (by omega) (by decide))).trans a1, a2,
    fun b' _ j hj hbne => (a2_ne _ (inj_b hj (by omega) hbne)).trans
      ((a1_ne _ (inj_b hj (by omega) hbne)).trans (a0_ne _ (inj_b hj (by omega) hbne))), hbmo⟩

private theorem maybeStartDemote_wrBkt5_ft {w b q_b r_b hd_b pAct : ℕ} {L : BlockPoolLayout}
    {t₁ : Memory.State} (hval : L.Valid w) (hw1 : Memory.WellFormed w t₁)
    (hfr1 : L.inFrontier t₁.frontier) (hb : b < L.M) (hP : pAct < L.maxBlks)
    (hq : q_b - 1 < 2 ^ L.ptrBits) (hr : r_b + L.K < 2 ^ L.ptrBits) :
    Memory.FramedTriple w t₁
      (maybeStartDemoteWrBkt5Prog (L, (b, (q_b, (r_b, (hd_b, pAct))))))
      20 L.bktMetaReg fun r t =>
      r = () ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t ∧
      L.rdBktMeta t.mem (L.bktStride * b + 0) = q_b - 1 ∧
      L.rdBktMeta t.mem (L.bktStride * b + 1) = r_b + L.K ∧
      L.rdBktMeta t.mem (L.bktStride * b + 2) = (hd_b + 5 * L.K) % (6 * L.K) ∧
      L.rdBktMeta t.mem (L.bktStride * b + 3) = 2 * L.K ∧
      L.rdBktMeta t.mem (L.bktStride * b + 4) = pAct ∧
      (∀ b' < L.M, ∀ j < 5, b' ≠ b →
        L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta t₁.mem (L.bktStride * b' + j)) ∧
      L.BktMetaOtherFrame t₁.mem t.mem := by
  have hpb := ptr_bounds hval
  have := hval.hK
  have h2K : 2 * L.K < 2 ^ L.ptrBits := (by omega : 2 * L.K < 6 * L.K).trans_le hpb.2.2.1
  unfold maybeStartDemoteWrBkt5Prog
  dsimp only
  rw [← bind_assoc, ← bind_assoc]
  refine (show Memory.FramedTriple w t₁ _ (12 + (4 + 4)) L.bktMetaReg _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call (maybeStartDemote_wrBkt3_ft hval hw1 hfr1 hb hq hr) le_rfl
    fun _ s₄ ⟨_, f₄, hw₄, a0, a1, a2, ao3, hbmo3⟩ _ => ?_
  have hf₄ : L.inFrontier s₄.frontier := f₄ ▸ hfr1
  have w4 := ft_wrBktMeta hval hw₄ hf₄ (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 4)
    (by omega)) (hP.trans_le hpb.2.2.2.2.2.2.1)
  refine Memory.FramedTriple.call w4 le_rfl fun _ s₅ ⟨_, f₅, hw₅, a4, a4_ne⟩ _ => ?_
  have w3 := ft_wrBktMeta hval hw₅ (f₅ ▸ hf₄) (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3)
    (by omega)) h2K
  refine w3.weaken le_rfl fun _ t ⟨_, ft, hw, a3, a3_ne⟩ _ => ?_
  have inj := fun {j j' : ℕ} (hj : j < 5) (hj' : j' < 5) (hne : j ≠ j') =>
    BlockPoolLayout.bktMeta_idx_inj (b := b) (b' := b) hval hj hj' (Or.inr hne.symm)
  have inj_b := fun {b' j' j : ℕ} (hj' : j' < 5) (hj : j < 5) (hbne : b' ≠ b) =>
    BlockPoolLayout.bktMeta_idx_inj (b := b) (b' := b') hval hj hj' (Or.inl hbne)
  have hbmo := (hbmo3.trans (bktMetaOtherFrame_of_bktMeta_slot hb (j := 4) (by omega)
    fun _ _ h => a4_ne _ h)).trans (bktMetaOtherFrame_of_bktMeta_slot hb (j := 3) (by omega)
    fun _ _ h => a3_ne _ h)
  exact ⟨rfl, ft.trans (f₅.trans f₄), hw,
    (a3_ne _ (inj (by omega) (by omega) (by decide))).trans
      ((a4_ne _ (inj (by omega) (by omega) (by decide))).trans a0),
    (a3_ne _ (inj (by omega) (by omega) (by decide))).trans
      ((a4_ne _ (inj (by omega) (by omega) (by decide))).trans a1),
    (a3_ne _ (inj (by omega) (by omega) (by decide))).trans
      ((a4_ne _ (inj (by omega) (by omega) (by decide))).trans a2),
    a3, (a3_ne _ (inj (by omega) (by omega) (by decide))).trans a4,
    fun b' hb' j hj hbne => (a3_ne _ (inj_b hj (by omega) hbne)).trans
      ((a4_ne _ (inj_b hj (by omega) hbne)).trans (ao3 b' hb' j hj hbne)), hbmo⟩

private theorem maybeStartDemote_writes_ft {w b q_b r_b hd_b pAct : ℕ} {L : BlockPoolLayout}
    {t₁ : Memory.State} (hval : L.Valid w) (hw1 : Memory.WellFormed w t₁)
    (hfr1 : L.inFrontier t₁.frontier) (hb : b < L.M) (hP : pAct < L.maxBlks)
    (hq : q_b - 1 < 2 ^ L.ptrBits) (hr : r_b + L.K < 2 ^ L.ptrBits) :
    Memory.FramedTriple w t₁
      (maybeStartDemoteWritesProg (L, (b, (q_b, (r_b, (hd_b, pAct))))))
      28 (L.bktMetaReg ∪ L.blkReg) fun r t =>
      r = () ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t ∧
      (∀ j < 8, t.mem (L.hdrBase + j) = t₁.mem (L.hdrBase + j)) ∧
      L.rdBktMeta t.mem (L.bktStride * b + 0) = q_b - 1 ∧
      L.rdBktMeta t.mem (L.bktStride * b + 1) = r_b + L.K ∧
      L.rdBktMeta t.mem (L.bktStride * b + 2) = (hd_b + 5 * L.K) % (6 * L.K) ∧
      L.rdBktMeta t.mem (L.bktStride * b + 3) = 2 * L.K ∧
      L.rdBktMeta t.mem (L.bktStride * b + 4) = pAct ∧
      (∀ b' < L.M, ∀ j < 5, b' ≠ b →
        L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta t₁.mem (L.bktStride * b' + j)) ∧
      L.BktMetaOtherFrame t₁.mem t.mem ∧
      L.rdBlkTag t.mem pAct = 2 ∧ L.rdBlkMeta1 t.mem pAct = b ∧
      (∀ Q < L.maxBlks, Q ≠ pAct → L.rdBlkTag t.mem Q = L.rdBlkTag t₁.mem Q ∧
        L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 t₁.mem Q) ∧
      (∀ Q < L.maxBlks, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 t₁.mem Q ∧
        L.rdUnresStack t.mem Q = L.rdUnresStack t₁.mem Q) := by
  have hd := hval.disj_pairs
  have hm5 := maybeStartDemote_wrBkt5_ft (hd_b := hd_b) hval hw1 hfr1 hb hP hq hr
  unfold maybeStartDemoteWritesProg
  refine (show Memory.FramedTriple w t₁ _ (20 + 8) (L.bktMetaReg ∪ L.blkReg) _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call hm5 Set.subset_union_left
    fun _ s₆ ⟨_, f₆, hw₆, a0, a1, a2, a3, a4, ao, hbmo⟩ hm1' => ?_
  have hf₆ : L.inFrontier s₆.frontier := f₆ ▸ hfr1
  refine (startJob_wrBlk2_ft hval hw₆ hf₆ hb hP).weaken Set.subset_union_right
    fun _ t ⟨_, ft, hw, htg, hm1, hblk_o, hm2u⟩ hm6 => ?_
  have hbm_6 := fun {idx : ℕ} (hi : idx < L.bktStride * L.M) =>
    rdPacked_eq_of_modifies_disj hval hf₆ L.reg_sub_fp.2.1 hd.2.1.2.2.1.symm hi hm6
  have hbk_1 := fun {idx : ℕ} (hi : idx < 4 * L.maxBlks) =>
    rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.2.1 hd.2.1.2.2.1 hi hm1'
  have hh : ∀ j < 8, t.mem (L.hdrBase + j) = t₁.mem (L.hdrBase + j) := fun j hj =>
    (hdr_eq_of_modifies_disj hf₆ hj hd.1.2.2.2.1.symm hm6).trans
      (hdr_eq_of_modifies_disj hfr1 hj hd.1.1.symm hm1')
  have hbmo' := hbmo.trans (BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hf₆
    hd.2.1.2.2.1.symm hm6)
  refine ⟨rfl, ft.trans f₆, hw, hh,
    (hbm_6 (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))).trans a0,
    (hbm_6 (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))).trans a1,
    (hbm_6 (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))).trans a2,
    (hbm_6 (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))).trans a3,
    (hbm_6 (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))).trans a4,
    fun b' hb' j hj ho => (hbm_6 (BlockPoolLayout.bktMeta_idx_lt hval hb' hj)).trans
      (ao b' hb' j hj ho),
    hbmo', htg, hm1,
    fun Q hQ hQp => ⟨(hblk_o Q hQ hQp).1.trans (hbk_1 (by omega)),
      (hblk_o Q hQ hQp).2.trans (hbk_1 (by omega))⟩,
    fun Q hQ => ⟨(hm2u Q hQ).1.trans (hbk_1 (by omega)),
      (hm2u Q hQ).2.trans (hbk_1 (by omega))⟩⟩

private structure MaybeStartDemoteMeta (bp : BlockPoolState) (b : ℕ) : Prop where
  P_lt : bp.slabOf b (bp.q b - 1) < bp.bFull
  P_tag1 : bp.blkTag (bp.slabOf b (bp.q b - 1)) = 1
  M_eq : (BlockPoolState.maybeStartDemoteState bp b).M = bp.M
  K_eq : (BlockPoolState.maybeStartDemoteState bp b).K = bp.K
  bFull_eq : (BlockPoolState.maybeStartDemoteState bp b).bFull = bp.bFull
  actCur_b : (BlockPoolState.maybeStartDemoteState bp b).actCur b = bp.K
  actCur_o : ∀ b' ≠ b, (BlockPoolState.maybeStartDemoteState bp b).actCur b' = bp.actCur b'
  q_o : ∀ b' ≠ b, (BlockPoolState.maybeStartDemoteState bp b).q b' = bp.q b'
  r_o : ∀ b' ≠ b, (BlockPoolState.maybeStartDemoteState bp b).r b' = bp.r b'
  head_o : ∀ b' ≠ b, (BlockPoolState.maybeStartDemoteState bp b).head b' = bp.head b'
  actCode_o : ∀ b' ≠ b, (BlockPoolState.maybeStartDemoteState bp b).actCode b' = bp.actCode b'
  blkTag_o : ∀ P ≠ bp.slabOf b (bp.q b - 1),
    (BlockPoolState.maybeStartDemoteState bp b).blkTag P = bp.blkTag P
  blkMeta1_o : ∀ P ≠ bp.slabOf b (bp.q b - 1),
    (BlockPoolState.maybeStartDemoteState bp b).blkMeta1 P = bp.blkMeta1 P

private theorem maybeStartDemote_meta {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hq_pos : 0 < bp.q b) : MaybeStartDemoteMeta bp b := by
  have hK := hv.K_pos
  set P_act := bp.slabOf b (bp.q b - 1)
  obtain ⟨hP_lt, hP_tag1, _, _⟩ := hv.slab_fwd b hb (bp.q b - 1) (by omega)
  have hf := bp.allocTbFor_unchanged P_act
  have hBf : (BlockPoolState.maybeStartDemoteState bp b).bFull = bp.bFull := by
    unfold BlockPoolState.bFull BlockPoolState.maybeStartDemoteState
    rw [hf.nSide, hf.K]
  refine
    { P_lt := hP_lt, P_tag1 := hP_tag1, M_eq := hf.M, K_eq := hf.K, bFull_eq := hBf
      actCur_b := ?_, actCur_o := fun b' hne => ?_
      q_o := fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hf.q b')
      r_o := fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hf.r b')
      head_o := fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hf.head b')
      actCode_o := fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hf.actCode b')
      blkTag_o := fun P hne => (Function.update_of_ne hne ..).trans (congrFun hf.blkTag P)
      blkMeta1_o := fun P hne => (Function.update_of_ne hne ..).trans (congrFun hf.blkMeta1 P) }
  · have hac : (BlockPoolState.maybeStartDemoteState bp b).actCode b = 2 * bp.K :=
      Function.update_self ..
    have hKm : (BlockPoolState.maybeStartDemoteState bp b).K = bp.K := by
      dsimp only [BlockPoolState.maybeStartDemoteState]
      exact hf.K
    rw [BlockPoolState.actCur_of_val hac]
    simp only [hKm, ite_eq_right (by omega : 2 * bp.K ≠ 0),
      ite_eq_right (by omega : ¬ 2 * bp.K ≤ bp.K)]
    omega
  · have hac : (BlockPoolState.maybeStartDemoteState bp b).actCode b' = bp.actCode b' :=
      (Function.update_of_ne hne ..).trans (congrFun hf.actCode b')
    exact @BlockPoolState.actCur_of_eq (BlockPoolState.maybeStartDemoteState bp b) bp b' hf.K hac

private theorem maybeStartDemote_rep_tailRing {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M) (hc0 : bp.actCode b = 0)
    (hq_pos : 0 < bp.q b) (ft₁ : t₁.frontier = s₀.frontier)
    (hmod2 : Memory.Modifies (L.bktMetaReg ∪ L.blkReg) t₁ t)
    (htr_1 : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t₁.mem b' rk = L.rdTailRing s₀.mem b' rk) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    ∀ b' < L.M, ∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
      L.rdTailRing t.mem b' ((bp'.head b' + k) % (6 * L.K)) =
        bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K)) := by
  dsimp only
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier t₁.frontier := ft₁ ▸ hfr
  have hm := maybeStartDemote_meta hcv (hrep.M_eq ▸ hb) hq_pos
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hK := hrep.K_eq
  have hKpos : 0 < L.K := hval.K_pos
  have hcur0 : bp.actCur b = 0 := by rw [BlockPoolState.actCur_of_val hc0, ite_eq_left rfl]
  intro b' hb' k hge hlt
  have hmod := Nat.mod_lt ((BlockPoolState.maybeStartDemoteState bp b).head b' + k)
    (by omega : 0 < 6 * L.K)
  have htr2 : L.rdTailRing t.mem b' (((BlockPoolState.maybeStartDemoteState bp b).head b' + k) %
        (6 * L.K)) =
      L.rdTailRing s₀.mem b' (((BlockPoolState.maybeStartDemoteState bp b).head b' + k) %
        (6 * L.K)) :=
    (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
      (Disjoint.union_left hd.2.1.2.1 hd.2.2.2.1.1.symm)
      (BlockPoolLayout.tailRing_idx_lt hb' hmod) hmod2).trans (htr_1 b' hb' _ hmod)
  rw [htr2]
  by_cases hbb : b' = b
  · subst hbb
    have hh_eq : (BlockPoolState.maybeStartDemoteState bp b').head b' =
        (bp.head b' + 5 * bp.K) % (6 * bp.K) := Function.update_self ..
    have hr_eq : (BlockPoolState.maybeStartDemoteState bp b').r b' = bp.r b' + bp.K :=
      Function.update_self ..
    have hge' : bp.K ≤ k := hm.actCur_b ▸ hge
    have hlt' : k < bp.r b' + bp.K := hr_eq ▸ hlt
    have hidx : (bp.head b' + 5 * bp.K + k) % (6 * L.K) =
        (bp.head b' + (k - bp.K)) % (6 * L.K) := by
      rw [← hK, show bp.head b' + 5 * bp.K + k = 6 * bp.K + (bp.head b' + (k - bp.K)) by omega,
        Nat.add_mod_left]
    have hK6 : 6 * bp.K = 6 * L.K := by rw [hK]
    rw [hh_eq, hK6, Nat.mod_add_mod, hidx]
    have h_old := hrep.bkt_tailRing b' hb' (k - bp.K) (hcur0 ▸ Nat.zero_le _) (by omega)
    dsimp only [BlockPoolState.maybeStartDemoteState]
    exact h_old.trans (congrFun (congrFun hf.tailRing b') _).symm
  · rw [hm.head_o b' hbb, ← hK]
    have h_old := hrep.bkt_tailRing b' hb' k (hm.actCur_o b' hbb ▸ hge) (hm.r_o b' hbb ▸ hlt)
    rw [← hK] at h_old
    dsimp only [BlockPoolState.maybeStartDemoteState]
    exact h_old.trans (congrFun (congrFun hf.tailRing b') _).symm

private theorem maybeStartDemote_rep_tailOwner {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t₁ t : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b)
    (hmod1 : Memory.Modifies (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) s₀ t₁)
    (ft₁ : t₁.frontier = s₀.frontier)
    (hmod2 : Memory.Modifies (L.bktMetaReg ∪ L.blkReg) t₁ t) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    ∀ ti, bp'.LiveTail ti →
      L.rdTailOwnerBkt t.mem ti = bp'.tailOwnerBkt ti ∧
      L.rdTailOwnerRing t.mem ti = bp'.tailOwnerRing ti := by
  dsimp only
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier t₁.frontier := ft₁ ▸ hfr
  have hm := maybeStartDemote_meta hcv (hrep.M_eq ▸ hb) hq_pos
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hcur0 : bp.actCur b = 0 := by rw [BlockPoolState.actCur_of_val hc0, ite_eq_left rfl]
  have hKpos := hcv.K_pos
  intro ti ⟨b', hb', k, hge, hlt, htr⟩
  have hlive : bp.LiveTail ti := by
    by_cases hbb : b' = b
    · subst hbb
      have hge' : bp.K ≤ k := hm.actCur_b ▸ hge
      have hlt' : k < bp.r b' + bp.K :=
        (Function.update_self .. : (BlockPoolState.maybeStartDemoteState bp b').r b' = _) ▸ hlt
      refine ⟨b', hm.M_eq ▸ hb', k - bp.K, hcur0 ▸ Nat.zero_le _, by omega, ?_⟩
      rw [← htr]
      dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [Function.update_self, hf.tailRing, hf.K, Nat.mod_add_mod,
        show bp.head b' + 5 * bp.K + k = 6 * bp.K + (bp.head b' + (k - bp.K)) by omega,
        Nat.add_mod_left]
    · refine ⟨b', hm.M_eq ▸ hb', k, hm.actCur_o b' hbb ▸ hge, hm.r_o b' hbb ▸ hlt, ?_⟩
      rw [← htr, hm.head_o b' hbb]
      dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [hf.tailRing, hf.K]
  have hti := (hcv.liveTail_lt hlive).trans_eq (by rw [hrep.M_eq, hrep.K_eq])
  have h16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
  have ho_eq := fun (c : ℕ) (hc : c < 16 * L.M * L.K) =>
    (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.2.2
      (Disjoint.union_left hd.2.1.2.2.2 hd.2.2.2.2) hc hmod2).trans
    (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.2 (Disjoint.union_left
      (Disjoint.union_left hd.1.2.2.2.2 hd.2.2.2.2) hd.2.2.2.1.2) hc hmod1)
  have hob : L.rdTailOwnerBkt t.mem ti = L.rdTailOwnerBkt s₀.mem ti := ho_eq (2 * ti) (by omega)
  have hor : L.rdTailOwnerRing t.mem ti = L.rdTailOwnerRing s₀.mem ti :=
    ho_eq (2 * ti + 1) (by omega)
  dsimp only [BlockPoolState.maybeStartDemoteState]
  rw [hf.tailOwnerBkt, hf.tailOwnerRing]
  exact ⟨hob.trans (hrep.tailOwnerBkt ti hlive), hor.trans (hrep.tailOwnerRing ti hlive)⟩

private theorem maybeStartDemote_rep_blkMeta2 {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hm2_1 : L.rdBlkMeta2 t₁.mem (bp.slabOf b (bp.q b - 1)) =
      (bp.allocTbFor (bp.slabOf b (bp.q b - 1))).blkMeta2 (bp.slabOf b (bp.q b - 1)))
    (hm2_o1 : ∀ Q < L.maxBlks, Q ≠ bp.slabOf b (bp.q b - 1) →
      L.rdBlkMeta2 t₁.mem Q = L.rdBlkMeta2 s₀.mem Q)
    (hm2_t : ∀ Q < L.maxBlks, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 t₁.mem Q) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    ∀ P ≤ bp'.bFull, L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P := by
  dsimp only
  have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  set pAct := bp.slabOf b (bp.q b - 1)
  have hf := bp.allocTbFor_unchanged pAct
  have hbf : (BlockPoolState.maybeStartDemoteState bp b).bFull = bp.bFull := by
    unfold BlockPoolState.bFull BlockPoolState.maybeStartDemoteState
    rw [hf.nSide, hf.K]
  intro P hP
  rw [hm2_t P ((hbf ▸ hP).trans_lt hbf_lt)]
  by_cases hPe : P = pAct
  · rw [hPe, hm2_1]
    rfl
  · rw [hm2_o1 P ((hbf ▸ hP).trans_lt hbf_lt) hPe, hrep.blkMeta2 P (hbf ▸ hP)]
    exact (hf.blkMeta2_ne P hPe).symm

private theorem maybeStartDemote_rep_tbPhys_ne {w b P : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t₁ t : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hq_pos : 0 < bp.q b) (ft₁ : t₁.frontier = s₀.frontier)
    (hmod2 : Memory.Modifies (L.bktMetaReg ∪ L.blkReg) t₁ t)
    (htp_o1 : ∀ tb' < 8 * L.M, tb' ≠
      (bp.allocTbFor (bp.slabOf b (bp.q b - 1))).blkMeta2 (bp.slabOf b (bp.q b - 1)) →
      L.rdTbPhysBlk t₁.mem tb' = L.rdTbPhysBlk s₀.mem tb')
    (hP : P ≤ (BlockPoolState.maybeStartDemoteState bp b).bFull)
    (hPe : P ≠ bp.slabOf b (bp.q b - 1))
    (ht : (BlockPoolState.maybeStartDemoteState bp b).blkTag P = 0 ∨
      (BlockPoolState.maybeStartDemoteState bp b).blkTag P = 2) :
    L.rdTbPhysBlk t.mem ((BlockPoolState.maybeStartDemoteState bp b).blkMeta2 P) =
      (BlockPoolState.maybeStartDemoteState bp b).tbPhysBlk
        ((BlockPoolState.maybeStartDemoteState bp b).blkMeta2 P) := by
  have hd := hval.disj_pairs
  set pAct := bp.slabOf b (bp.q b - 1)
  have hm := maybeStartDemote_meta hcv (hrep.M_eq ▸ hb) hq_pos
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have htb_new := (bp.allocTbFor_meta2_top pAct).1
  have h_old : bp.blkTag P = 0 ∨ bp.blkTag P = 2 := by simpa [hm.blkTag_o P hPe] using ht
  have htb_old : bp.blkMeta2 P < 8 * L.M :=
    (hcv.tbAlloc.tb_fwd P (hm.bFull_eq ▸ hP) h_old).1.trans_le
      (hrep.M_eq ▸ hcv.tbAlloc.tbHighWater_le_max)
  have hne_tb : bp.blkMeta2 P ≠ (bp.allocTbFor pAct).blkMeta2 pAct := by
    rw [htb_new]
    split_ifs with hp
    · exact (hcv.tbAlloc.freeTb_valid (bp.freeTbTop - 1)
        (Nat.sub_lt hp Nat.one_pos)).2 P (hm.bFull_eq ▸ hP) h_old
    · exact (hcv.tbAlloc.tb_fwd P (hm.bFull_eq ▸ hP) h_old).1.ne
  have hm2_eq : (BlockPoolState.maybeStartDemoteState bp b).blkMeta2 P = bp.blkMeta2 P :=
    (bp.allocTbFor_unchanged pAct).blkMeta2_ne P hPe
  have etp : L.rdTbPhysBlk t.mem (bp.blkMeta2 P) = L.rdTbPhysBlk t₁.mem (bp.blkMeta2 P) :=
    rdPacked_eq_of_modifies_disj hval (ft₁ ▸ hfr) L.reg_sub_fp.2.2.2.1
      (Disjoint.union_left hd.2.1.2.1 hd.2.2.2.1.1.symm)
      (BlockPoolLayout.tb_idx_lt htb_old).2 hmod2
  rw [hm2_eq, etp, htp_o1 _ htb_old hne_tb, hrep.tbPhysBlk P (hm.bFull_eq ▸ hP) h_old]
  unfold BlockPoolState.maybeStartDemoteState BlockPoolState.allocTbFor
  split_ifs with hp
  · dsimp only
    rw [htb_new, ite_eq_left hp] at hne_tb
    rw [Function.update_of_ne hne_tb]
  · dsimp only
    rw [htb_new, ite_eq_right hp] at hne_tb
    rw [Function.update_of_ne hne_tb]

private theorem maybeStartDemote_rep_tb {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M) (hq_pos : 0 < bp.q b)
    (ft₁ : t₁.frontier = s₀.frontier) (hmod2 : Memory.Modifies (L.bktMetaReg ∪ L.blkReg) t₁ t)
    (htp_1 : L.rdTbPhysBlk t₁.mem
      ((bp.allocTbFor (bp.slabOf b (bp.q b - 1))).blkMeta2 (bp.slabOf b (bp.q b - 1))) =
      bp.slabOf b (bp.q b - 1))
    (htp_o1 : ∀ tb' < 8 * L.M, tb' ≠
      (bp.allocTbFor (bp.slabOf b (bp.q b - 1))).blkMeta2 (bp.slabOf b (bp.q b - 1)) →
      L.rdTbPhysBlk t₁.mem tb' = L.rdTbPhysBlk s₀.mem tb')
    (hftb_1 : ∀ i < 8 * L.M, L.rdFreeTbStack t₁.mem i = L.rdFreeTbStack s₀.mem i) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    (∀ i < bp'.freeTbTop, L.rdFreeTbStack t.mem i = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier t₁.frontier := ft₁ ▸ hfr
  set pAct := bp.slabOf b (bp.q b - 1)
  have htb_new := (bp.allocTbFor_meta2_top pAct).1
  refine ⟨fun i hi => ?_, fun P hP ht => ?_⟩
  · have hi8 : i < 8 * L.M := hi.trans_le ((bp.allocTbFor_meta2_top pAct).2.2.1.trans
      (hrep.M_eq ▸ hcv.freeTbTop_le_max))
    have e2 : L.rdFreeTbStack t.mem i = L.rdFreeTbStack t₁.mem i :=
      rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
        (Disjoint.union_left hd.2.1.2.1 hd.2.2.2.1.1.symm) (BlockPoolLayout.tb_idx_lt hi8).1 hmod2
    rw [e2, hftb_1 i hi8, hrep.freeTbStack i (hi.trans_le (bp.allocTbFor_meta2_top pAct).2.2.1)]
    dsimp only [BlockPoolState.maybeStartDemoteState]
    exact (bp.allocTbFor_meta2_top pAct).2.2.2 ▸ rfl
  · have htb_lt_new : (bp.allocTbFor pAct).blkMeta2 pAct < 8 * L.M := by
      rw [htb_new]
      split_ifs with hp
      · exact hrep.M_eq ▸ hcv.freeTbStack_top_lt hp
      · exact hrep.M_eq ▸ hcv.tbHighWater_lt_of_freeTbTop_zero (by omega)
    by_cases hPe : P = pAct
    · subst hPe
      rw [show (BlockPoolState.maybeStartDemoteState bp b).blkMeta2 pAct =
        (bp.allocTbFor pAct).blkMeta2 pAct from rfl]
      have e2 : L.rdTbPhysBlk t.mem ((bp.allocTbFor pAct).blkMeta2 pAct) =
          L.rdTbPhysBlk t₁.mem ((bp.allocTbFor pAct).blkMeta2 pAct) :=
        rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
          (Disjoint.union_left hd.2.1.2.1 hd.2.2.2.1.1.symm)
          (BlockPoolLayout.tb_idx_lt htb_lt_new).2 hmod2
      rw [e2, htp_1]
      dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [htb_new]
      exact (bp.allocTbFor_meta2_top pAct).2.1.symm
    · exact maybeStartDemote_rep_tbPhys_ne hval hfr hrep hcv hb hq_pos ft₁ hmod2 htp_o1 hP hPe ht

private theorem maybeStartDemote_rep_bktMeta {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M)
    (hq_pos : 0 < bp.q b)
    (hbm_0 : L.rdBktMeta t.mem (L.bktStride * b + 0) = bp.q b - 1)
    (hbm_1 : L.rdBktMeta t.mem (L.bktStride * b + 1) = bp.r b + L.K)
    (hbm_2 : L.rdBktMeta t.mem (L.bktStride * b + 2) = (bp.head b + 5 * L.K) % (6 * L.K))
    (hbm_3 : L.rdBktMeta t.mem (L.bktStride * b + 3) = 2 * L.K)
    (hbm_4 : L.rdBktMeta t.mem (L.bktStride * b + 4) = bp.slabOf b (bp.q b - 1))
    (hbm_all : ∀ b' < L.M, ∀ j < 5, b' ≠ b →
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₀.mem (L.bktStride * b' + j)) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    ∀ b' < L.M, let s := L.bktStride * b'
      L.rdBktMeta t.mem (s + 0) = bp'.q b' ∧ L.rdBktMeta t.mem (s + 1) = bp'.r b' ∧
      L.rdBktMeta t.mem (s + 2) = bp'.head b' ∧ L.rdBktMeta t.mem (s + 3) = bp'.actCode b' ∧
      (bp'.actCode b' ≠ 0 → L.rdBktMeta t.mem (s + 4) = bp'.actBlk b') := by
  dsimp only
  have hm := maybeStartDemote_meta hcv (hrep.M_eq ▸ hb) hq_pos
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  intro b' hb'
  refine ⟨?_, ?_, ?_, ?_, fun hne => ?_⟩
  · by_cases hbb : b' = b
    · subst hbb
      dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [hbm_0, Function.update_self]
    · rw [hbm_all b' hb' 0 (by omega) hbb, hrep.bkt_q b' hb', hm.q_o b' hbb]
  · by_cases hbb : b' = b
    · subst hbb
      dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [hbm_1, ← hrep.K_eq, Function.update_self]
    · rw [hbm_all b' hb' 1 (by omega) hbb, hrep.bkt_r b' hb', hm.r_o b' hbb]
  · by_cases hbb : b' = b
    · subst hbb
      dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [hbm_2, ← hrep.K_eq, Function.update_self]
    · rw [hbm_all b' hb' 2 (by omega) hbb, hrep.bkt_head b' hb', hm.head_o b' hbb]
  · by_cases hbb : b' = b
    · subst hbb
      dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [hbm_3, ← hrep.K_eq, Function.update_self]
    · rw [hbm_all b' hb' 3 (by omega) hbb, hrep.bkt_actCode b' hb', hm.actCode_o b' hbb]
  · by_cases hbb : b' = b
    · subst hbb
      dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [hbm_4, Function.update_self]
    · rw [hbm_all b' hb' 4 (by omega) hbb, hrep.bkt_actBlk b' hb' (hm.actCode_o b' hbb ▸ hne)]
      dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [Function.update_of_ne hbb]
      exact (congrFun hf.actBlk b').symm

private theorem maybeStartDemote_rep_slabOf {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M) (hq_pos : 0 < bp.q b)
    (hmod1 : Memory.Modifies (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) s₀ t₁)
    (ft₁ : t₁.frontier = s₀.frontier)
    (hmod2 : Memory.Modifies (L.bktMetaReg ∪ L.blkReg) t₁ t) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    ∀ b' < L.M, ∀ vp < bp'.q b', L.rdSlabOf t.mem b' vp = bp'.slabOf b' vp := by
  dsimp only
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier t₁.frontier := ft₁ ▸ hfr
  have hm := maybeStartDemote_meta hcv (hrep.M_eq ▸ hb) hq_pos
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  intro b' hb' vp hvp
  have hvp' : vp < bp.q b' := by
    by_cases hbb : b' = b
    · subst hbb
      have : (BlockPoolState.maybeStartDemoteState bp b').q b' = bp.q b' - 1 :=
        Function.update_self ..
      omega
    · exact hm.q_o b' hbb ▸ hvp
  have hm_s := (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.1
    (Disjoint.union_left hd.2.1.1 hd.2.2.1.2.1.symm)
    (BlockPoolLayout.slabOf_idx_lt hb'
      (hrep.maxSlabs_eq ▸ hvp'.trans_le (hcv.bkt_bounds b' (hrep.M_eq ▸ hb')).1)) hmod2).trans
    (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.1
      (Disjoint.union_left (Disjoint.union_left hd.1.2.1 hd.2.2.1.2.1.symm) hd.2.2.1.1.symm)
      (BlockPoolLayout.slabOf_idx_lt hb'
        (hrep.maxSlabs_eq ▸ hvp'.trans_le (hcv.bkt_bounds b' (hrep.M_eq ▸ hb')).1)) hmod1)
  exact hm_s.trans
    ((hrep.bkt_slabOf b' hb' vp hvp').trans (congrFun (congrFun hf.slabOf b') vp).symm)

private theorem maybeStartDemote_rep_blk {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hq_pos : 0 < bp.q b)
    (htg_1 : ∀ Q < L.maxBlks, L.rdBlkTag t₁.mem Q = L.rdBlkTag s₀.mem Q ∧
      L.rdBlkMeta1 t₁.mem Q = L.rdBlkMeta1 s₀.mem Q ∧
      L.rdUnresStack t₁.mem Q = L.rdUnresStack s₀.mem Q)
    (htg_p : L.rdBlkTag t.mem (bp.slabOf b (bp.q b - 1)) = 2)
    (hm1_p : L.rdBlkMeta1 t.mem (bp.slabOf b (bp.q b - 1)) = b)
    (hblk_o : ∀ Q < L.maxBlks, Q ≠ bp.slabOf b (bp.q b - 1) →
      L.rdBlkTag t.mem Q = L.rdBlkTag t₁.mem Q ∧ L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 t₁.mem Q)
    (hm2u_t : ∀ Q < L.maxBlks, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 t₁.mem Q ∧
      L.rdUnresStack t.mem Q = L.rdUnresStack t₁.mem Q) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    (∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P ∧
      (P < bp'.bFull → L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P)) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t.mem i = bp'.unresStack i) := by
  have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hm := maybeStartDemote_meta hcv (hrep.M_eq ▸ hb) hq_pos
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  refine ⟨fun P hP => ⟨?_, fun hPlt => ?_⟩, fun i hi => ?_⟩
  · have hPm : P < L.maxBlks := (hm.bFull_eq ▸ hP).trans_lt hbf_lt
    by_cases hPe : P = bp.slabOf b (bp.q b - 1)
    · dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [hPe, htg_p, Function.update_self]
    · rw [(hblk_o P hPm hPe).1, (htg_1 P hPm).1, hrep.blkTag P (hm.bFull_eq ▸ hP),
        hm.blkTag_o P hPe]
  · have hPm : P < L.maxBlks := (hm.bFull_eq ▸ hP).trans_lt hbf_lt
    by_cases hPe : P = bp.slabOf b (bp.q b - 1)
    · dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [hPe, hm1_p, Function.update_self]
    · rw [(hblk_o P hPm hPe).2, (htg_1 P hPm).2.1,
        hrep.blkMeta1 P (hm.bFull_eq ▸ hPlt), hm.blkMeta1_o P hPe]
  · dsimp only [BlockPoolState.maybeStartDemoteState]
    have hi_lt : i < L.maxBlks :=
      (hf.unresLen ▸ hi).trans_le (hcv.unresLen_le_bFull.trans hbf_lt.le)
    rw [(hm2u_t i hi_lt).2, (htg_1 i hi_lt).2.2]
    exact (hrep.unresStack i (hf.unresLen ▸ hi)).trans
      (congrFun hf.unresStack i).symm

private theorem maybeStartDemote_rep_hdr {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hrep : BlockPoolRep L bp s₀.mem)
    (hh2_1 : t₁.mem (L.hdrBase + 2) = (bp.allocTbFor (bp.slabOf b (bp.q b - 1))).tbHighWater)
    (hh3_1 : t₁.mem (L.hdrBase + 3) = (bp.allocTbFor (bp.slabOf b (bp.q b - 1))).freeTbTop)
    (hh_o1 : ∀ j < 8, j ≠ 2 → j ≠ 3 → t₁.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j))
    (hh_t : ∀ j < 8, t.mem (L.hdrBase + j) = t₁.mem (L.hdrBase + j)) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    t.mem (L.hdrBase + 0) = bp'.nSide ∧ t.mem (L.hdrBase + 1) = bp'.unresLen ∧
    t.mem (L.hdrBase + 2) = bp'.tbHighWater ∧ t.mem (L.hdrBase + 3) = bp'.freeTbTop ∧
    t.mem (L.hdrBase + 4) = bp'.topSwapAct ∧ t.mem (L.hdrBase + 5) = bp'.topSwapSrc ∧
    t.mem (L.hdrBase + 6) = bp'.topSwapDst ∧ t.mem (L.hdrBase + 7) = bp'.topSwapCur := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  dsimp only [BlockPoolState.maybeStartDemoteState]
  rw [hf.nSide, hf.unresLen, hf.topSwapAct, hf.topSwapSrc, hf.topSwapDst, hf.topSwapCur]
  exact
    ⟨(hh_t 0 (by omega)).trans ((hh_o1 0 (by omega) (by decide) (by decide)).trans hrep.hdr_nSide),
   (hh_t 1 (by omega)).trans ((hh_o1 1 (by omega) (by decide) (by decide)).trans hrep.hdr_unresLen),
   (hh_t 2 (by omega)).trans hh2_1, (hh_t 3 (by omega)).trans hh3_1,
   (hh_t 4 (by omega)).trans
     ((hh_o1 4 (by omega) (by decide) (by decide)).trans hrep.hdr_topSwapAct),
   (hh_t 5 (by omega)).trans
     ((hh_o1 5 (by omega) (by decide) (by decide)).trans hrep.hdr_topSwapSrc),
   (hh_t 6 (by omega)).trans
     ((hh_o1 6 (by omega) (by decide) (by decide)).trans hrep.hdr_topSwapDst),
   (hh_t 7 (by omega)).trans
     ((hh_o1 7 (by omega) (by decide) (by decide)).trans hrep.hdr_topSwapCur)⟩

private structure MaybeStartDemoteAllocOut (L : BlockPoolLayout) (bp : BlockPoolState) (b : ℕ)
    (s₀ t₁ : Memory.State) : Prop where
  hm2_1 : L.rdBlkMeta2 t₁.mem (bp.slabOf b (bp.q b - 1)) =
    (bp.allocTbFor (bp.slabOf b (bp.q b - 1))).blkMeta2 (bp.slabOf b (bp.q b - 1))
  hm2_o1 : ∀ Q < L.maxBlks, Q ≠ bp.slabOf b (bp.q b - 1) →
    L.rdBlkMeta2 t₁.mem Q = L.rdBlkMeta2 s₀.mem Q
  htg_1 : ∀ Q < L.maxBlks, L.rdBlkTag t₁.mem Q = L.rdBlkTag s₀.mem Q ∧
    L.rdBlkMeta1 t₁.mem Q = L.rdBlkMeta1 s₀.mem Q ∧
    L.rdUnresStack t₁.mem Q = L.rdUnresStack s₀.mem Q
  htp_1 : L.rdTbPhysBlk t₁.mem
    ((bp.allocTbFor (bp.slabOf b (bp.q b - 1))).blkMeta2 (bp.slabOf b (bp.q b - 1))) =
    bp.slabOf b (bp.q b - 1)
  htp_o1 : ∀ tb' < 8 * L.M, tb' ≠
    (bp.allocTbFor (bp.slabOf b (bp.q b - 1))).blkMeta2 (bp.slabOf b (bp.q b - 1)) →
    L.rdTbPhysBlk t₁.mem tb' = L.rdTbPhysBlk s₀.mem tb'
  hftb_1 : ∀ i < 8 * L.M, L.rdFreeTbStack t₁.mem i = L.rdFreeTbStack s₀.mem i
  htr_1 : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t₁.mem b' rk = L.rdTailRing s₀.mem b' rk

private structure MaybeStartDemoteWriteOut (L : BlockPoolLayout) (bp : BlockPoolState) (b : ℕ)
    (t₁ t : Memory.State) : Prop where
  hbkt_5 : L.rdBktMeta t.mem (L.bktStride * b + 0) = bp.q b - 1 ∧
    L.rdBktMeta t.mem (L.bktStride * b + 1) = bp.r b + L.K ∧
    L.rdBktMeta t.mem (L.bktStride * b + 2) = (bp.head b + 5 * L.K) % (6 * L.K) ∧
    L.rdBktMeta t.mem (L.bktStride * b + 3) = 2 * L.K ∧
    L.rdBktMeta t.mem (L.bktStride * b + 4) = bp.slabOf b (bp.q b - 1)
  hbm_o : ∀ b' < L.M, ∀ j < 5, b' ≠ b →
    L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta t₁.mem (L.bktStride * b' + j)
  hblk_w : L.rdBlkTag t.mem (bp.slabOf b (bp.q b - 1)) = 2 ∧
    L.rdBlkMeta1 t.mem (bp.slabOf b (bp.q b - 1)) = b ∧
    (∀ Q < L.maxBlks, Q ≠ bp.slabOf b (bp.q b - 1) →
      L.rdBlkTag t.mem Q = L.rdBlkTag t₁.mem Q ∧ L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 t₁.mem Q) ∧
    (∀ Q < L.maxBlks, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 t₁.mem Q ∧
      L.rdUnresStack t.mem Q = L.rdUnresStack t₁.mem Q)

private theorem maybeStartDemote_rep {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M) (hc0 : bp.actCode b = 0)
    (hq_pos : 0 < bp.q b) (hm1 : Memory.Modifies (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) s₀ t₁)
    (ft₁ : t₁.frontier = s₀.frontier) (hm2 : Memory.Modifies (L.bktMetaReg ∪ L.blkReg) t₁ t)
    (hh : t.mem (L.hdrBase + 0) = (BlockPoolState.maybeStartDemoteState bp b).nSide ∧
      t.mem (L.hdrBase + 1) = (BlockPoolState.maybeStartDemoteState bp b).unresLen ∧
      t.mem (L.hdrBase + 2) = (BlockPoolState.maybeStartDemoteState bp b).tbHighWater ∧
      t.mem (L.hdrBase + 3) = (BlockPoolState.maybeStartDemoteState bp b).freeTbTop ∧
      t.mem (L.hdrBase + 4) = (BlockPoolState.maybeStartDemoteState bp b).topSwapAct ∧
      t.mem (L.hdrBase + 5) = (BlockPoolState.maybeStartDemoteState bp b).topSwapSrc ∧
      t.mem (L.hdrBase + 6) = (BlockPoolState.maybeStartDemoteState bp b).topSwapDst ∧
      t.mem (L.hdrBase + 7) = (BlockPoolState.maybeStartDemoteState bp b).topSwapCur)
    (ha : MaybeStartDemoteAllocOut L bp b s₀ t₁) (hw : MaybeStartDemoteWriteOut L bp b t₁ t) :
    BlockPoolRep L (BlockPoolState.maybeStartDemoteState bp b) t.mem := by
  have hd := hval.disj_pairs
  have hm := maybeStartDemote_meta hcv (hrep.M_eq ▸ hb) hq_pos
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hbm_all := fun b' hb' j hj ho => (hw.hbm_o b' hb' j hj ho).trans
    (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.1
      (Disjoint.union_left (Disjoint.union_left hd.1.1 hd.2.1.2.2.1.symm) hd.2.1.2.1.symm)
      (BlockPoolLayout.bktMeta_idx_lt hval hb' hj) hm1)
  have htl := maybeStartDemote_rep_tailRing hval hfr hrep hcv hb hc0 hq_pos ft₁ hm2 ha.htr_1
  have hto := maybeStartDemote_rep_tailOwner hval hfr hrep hcv hb hc0 hq_pos hm1 ft₁ hm2
  have hm2b := maybeStartDemote_rep_blkMeta2 hrep hcv ha.hm2_1 ha.hm2_o1
    fun Q hQ => (hw.hblk_w.2.2.2 Q hQ).1
  have htb := maybeStartDemote_rep_tb hval hfr hrep hcv hb hq_pos ft₁ hm2 ha.htp_1 ha.htp_o1
    ha.hftb_1
  have hbkt := maybeStartDemote_rep_bktMeta hrep hcv hb hq_pos hw.hbkt_5.1 hw.hbkt_5.2.1
    hw.hbkt_5.2.2.1 hw.hbkt_5.2.2.2.1 hw.hbkt_5.2.2.2.2 hbm_all
  have hsl := maybeStartDemote_rep_slabOf hval hfr hrep hcv hb hq_pos hm1 ft₁ hm2
  have hbl := maybeStartDemote_rep_blk hrep hcv hb hq_pos ha.htg_1 hw.hblk_w.1 hw.hblk_w.2.1
    hw.hblk_w.2.2.1 hw.hblk_w.2.2.2
  exact
    { M_eq := hm.M_eq.trans hrep.M_eq, K_eq := hm.K_eq.trans hrep.K_eq
      maxSlabs_eq := by
        dsimp only [BlockPoolState.maybeStartDemoteState]
        exact hf.maxSlabs.trans hrep.maxSlabs_eq
      nSide_lt := by
        dsimp only [BlockPoolState.maybeStartDemoteState]
        rw [hf.nSide]
        exact hrep.nSide_lt
      nSide_fits := by
        dsimp only [BlockPoolState.maybeStartDemoteState]
        exact hf.nSide ▸ hrep.nSide_fits
      hdr_nSide := hh.1, hdr_unresLen := hh.2.1, hdr_tbHighWater := hh.2.2.1
      hdr_freeTbTop := hh.2.2.2.1, hdr_topSwapAct := hh.2.2.2.2.1
      hdr_topSwapSrc := hh.2.2.2.2.2.1, hdr_topSwapDst := hh.2.2.2.2.2.2.1
      hdr_topSwapCur := hh.2.2.2.2.2.2.2
      bkt_q := fun b' hb' => (hbkt b' hb').1, bkt_r := fun b' hb' => (hbkt b' hb').2.1
      bkt_head := fun b' hb' => (hbkt b' hb').2.2.1
      bkt_actCode := fun b' hb' => (hbkt b' hb').2.2.2.1
      bkt_actBlk := fun b' hb' => (hbkt b' hb').2.2.2.2
      bkt_slabOf := hsl, bkt_tailRing := htl, blkTag := fun P hP => (hbl.1 P hP).1
      blkMeta1 := fun P hP => (hbl.1 P hP.le).2 hP, blkMeta2 := hm2b
      unresStack := hbl.2, freeTbStack := htb.1, tbPhysBlk := htb.2
      tailOwnerBkt := fun ti hl => (hto ti hl).1, tailOwnerRing := fun ti hl => (hto ti hl).2 }

private theorem maybeStartDemote_setup {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hq_pos : 0 < bp.q b) :
    bp.slabOf b (bp.q b - 1) < L.maxBlks ∧ s₀.mem (L.hdrBase + 3) ≤ 8 * L.M ∧
    (0 < s₀.mem (L.hdrBase + 3) →
      L.rdFreeTbStack s₀.mem (s₀.mem (L.hdrBase + 3) - 1) < 8 * L.M) ∧
    (s₀.mem (L.hdrBase + 3) = 0 → s₀.mem (L.hdrBase + 2) < 8 * L.M) ∧
    bp.q b - 1 < 2 ^ L.ptrBits ∧ bp.r b + L.K < 2 ^ L.ptrBits ∧
    (if 0 < bp.freeTbTop then L.rdFreeTbStack s₀.mem (bp.freeTbTop - 1) else bp.tbHighWater) =
      (bp.allocTbFor (bp.slabOf b (bp.q b - 1))).blkMeta2 (bp.slabOf b (bp.q b - 1)) ∧
    (if 0 < bp.freeTbTop then bp.tbHighWater else bp.tbHighWater + 1) =
      (bp.allocTbFor (bp.slabOf b (bp.q b - 1))).tbHighWater ∧
    (if 0 < bp.freeTbTop then bp.freeTbTop - 1 else bp.freeTbTop) =
      (bp.allocTbFor (bp.slabOf b (bp.q b - 1))).freeTbTop := by
  have hM := hrep.M_eq
  have hK := hrep.K_eq
  have hpb := ptr_bounds hval
  have hvp_lt : bp.q b - 1 < bp.q b := Nat.sub_lt hq_pos Nat.one_pos
  have hbf_lt := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have hP_lt : bp.slabOf b (bp.q b - 1) < L.maxBlks :=
    (hcv.slab_fwd b (hM ▸ hb) (bp.q b - 1) hvp_lt).1.trans hbf_lt
  have hr_lt : bp.r b < 6 * L.K := hK ▸ (hcv.bkt_bounds b (hM ▸ hb)).2.1
  have hft_le : s₀.mem (L.hdrBase + 3) ≤ 8 * L.M := hrep.hdr_freeTbTop ▸ hM ▸ hcv.freeTbTop_le_max
  have hpop : 0 < s₀.mem (L.hdrBase + 3) →
      L.rdFreeTbStack s₀.mem (s₀.mem (L.hdrBase + 3) - 1) < 8 * L.M := fun hp => by
    rw [hrep.hdr_freeTbTop] at hp ⊢
    rw [hrep.freeTbStack _ (by omega)]
    exact hM ▸ hcv.freeTbStack_top_lt hp
  have hnew : s₀.mem (L.hdrBase + 3) = 0 → s₀.mem (L.hdrBase + 2) < 8 * L.M := fun hz => by
    rw [hrep.hdr_freeTbTop] at hz
    rw [hrep.hdr_tbHighWater, ← hM]
    exact hcv.tbHighWater_lt_of_freeTbTop_zero hz
  have hq_fit : bp.q b - 1 < 2 ^ L.ptrBits :=
    (hvp_lt.trans_le (hcv.bkt_bounds b (hM ▸ hb)).1).trans (hrep.maxSlabs_eq ▸ hpb.2.2.2.2.2.1)
  have hr_fit : bp.r b + L.K < 2 ^ L.ptrBits :=
    (by omega : bp.r b + L.K < 8 * L.K).trans_le ((Nat.le_mul_of_pos_left _ hval.hM).trans
      (by
        rw [show 8 * L.M * L.K = L.M * (8 * L.K) by ring] at hpb
        exact hpb.2.2.2.2.1))
  have hall_eq : (if 0 < bp.freeTbTop then L.rdFreeTbStack s₀.mem (bp.freeTbTop - 1)
      else bp.tbHighWater) =
      (bp.allocTbFor (bp.slabOf b (bp.q b - 1))).blkMeta2 (bp.slabOf b (bp.q b - 1)) := by
    rw [(bp.allocTbFor_meta2_top (bp.slabOf b (bp.q b - 1))).1]
    split_ifs with hp
    · exact hrep.freeTbStack _ (Nat.sub_lt hp Nat.one_pos)
    · rfl
  refine ⟨hP_lt, hft_le, hpop, hnew, hq_fit, hr_fit, hall_eq, ?_, ?_⟩
  · unfold BlockPoolState.allocTbFor
    split_ifs
    · rfl
    · rfl
  · unfold BlockPoolState.allocTbFor
    split_ifs
    · rfl
    · rfl

private theorem maybeStartDemoteRead_ft {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M) (hq_pos : 0 < bp.q b) :
    Memory.FramedTriple w s₀ (maybeStartDemoteReadProg (L, b)) 8 ∅ fun r t =>
      r = (bp.q b, (bp.r b, (bp.head b, bp.slabOf b (bp.q b - 1)))) ∧ t = s₀ := by
  have hvp_lt : bp.q b - 1 < bp.q b := Nat.sub_lt hq_pos Nat.one_pos
  have hq_le : bp.q b ≤ L.maxSlabs := hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1
  have hso : Memory.FramedTriple w s₀ (rdSlabOfIdxProg (L, b * L.maxSlabs + (bp.q b - 1))) 2 ∅
      fun r t => r = bp.slabOf b (bp.q b - 1) ∧ t = s₀ :=
    (ft_rdSlabOf hval hfr (BlockPoolLayout.slabOf_idx_lt hb (hvp_lt.trans_le hq_le))).mono le_rfl
      fun _ _ h => ⟨h.1.trans (hrep.bkt_slabOf b hb (bp.q b - 1) hvp_lt), h.2⟩
  unfold maybeStartDemoteReadProg
  refine (show Memory.FramedTriple w s₀ _ (2 + (2 + (2 + (2 + 0)))) ∅ _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq (hrep.bkt_q b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega))) (Set.empty_subset _)
    (Memory.FramedTriple.call_eq (hrep.bkt_r b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))) (Set.empty_subset _)
    (Memory.FramedTriple.call_eq (hrep.bkt_head b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega))) (Set.empty_subset _)
    (Memory.FramedTriple.call_eq hso (Set.empty_subset _) (Memory.FramedTriple.pure ⟨rfl, rfl⟩))))

private theorem maybeStartDemoteProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b) :
    Memory.FramedTriple w s₀ (maybeStartDemoteProg (L, b)) 48 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (BlockPoolState.maybeStartDemoteState bp b) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  obtain ⟨hP_lt, hft_le, hpop, hnew, hq_fit, hr_fit, hall_eq, h2e, h3e⟩ :=
    maybeStartDemote_setup hval hrep hcv hb hq_pos
  unfold maybeStartDemoteProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (8 + (12 + 28)) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq
    (maybeStartDemoteRead_ft hval hfr hrep hcv hb hq_pos) (Set.empty_subset _) ?_
  have hal := allocTbForProg_framedTriple hval hwf hfr hP_lt hft_le hpop hnew
  refine Memory.FramedTriple.call hal (Set.union_subset (Set.union_subset L.reg_sub_fp.1
    L.reg_sub_fp.2.2.2.2.1) L.reg_sub_fp.2.2.2.1)
    fun _ t₁ ⟨_, ft₁, hw₁, hh2, hh3, hh_o, hm2_1, hm2_o, htg_1, htp_1, htp_o, hftb_1, htr_1⟩
      hm1 => ?_
  have hwr := maybeStartDemote_writes_ft (hd_b := bp.head b) hval hw₁ (ft₁ ▸ hfr) hb hP_lt
    hq_fit hr_fit
  refine hwr.weaken (Set.union_subset L.reg_sub_fp.2.1 L.reg_sub_fp.2.2.2.2.1)
    fun _ t ⟨_, ft, hw, hh_t, hbm0, hbm1, hbm2, hbm3, hbm4, hbm_o, hbmo2, htg_p, hm1_p,
      hblk_o, hm2u⟩ hm2 => ?_
  rw [hrep.hdr_tbHighWater] at hh2 hm2_1 htp_1 htp_o
  rw [hrep.hdr_freeTbTop] at hh2 hh3 hm2_1 htp_1 htp_o
  rw [h2e] at hh2
  rw [h3e] at hh3
  rw [hall_eq] at hm2_1 htp_1 htp_o
  have hrep' := maybeStartDemote_rep hval hfr hrep hcv hb hc0 hq_pos hm1 ft₁ hm2
    (maybeStartDemote_rep_hdr hrep hh2 hh3 hh_o hh_t)
    ⟨hm2_1, hm2_o, htg_1, htp_1, htp_o, hftb_1, htr_1⟩
    ⟨⟨hbm0, hbm1, hbm2, hbm3, hbm4⟩, hbm_o, ⟨htg_p, hm1_p, hblk_o, hm2u⟩⟩
  have hd := hval.disj_pairs
  have hbmo1 := BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr
    (Disjoint.union_left (Disjoint.union_left hd.1.1 hd.2.1.2.2.1.symm) hd.2.1.2.1.symm) hm1
  exact ⟨rfl, ft.trans ft₁, hw, hrep', hbmo1.trans hbmo2⟩

private def MaybeStartDemoteMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ b < L.M ∧ bp.actCode b = 0 ∧ 0 < bp.q b

private theorem realizesBounded_maybeStartDemoteRead :
    RealizesBounded .exact maybeStartDemoteReadProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ)))) MaybeStartDemoteMetaPre (fun _ _ => 0) := by
  have hbm_r := realizesBounded_rdBktMeta
  have hso_r := realizesBounded_rdSlabOfIdx
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc0, hq_pos⟩ := h
    have hvp_lt : bp.q b - 1 < bp.q b := Nat.sub_lt hq_pos Nat.one_pos
    have hq_le : bp.q b ≤ L.maxSlabs := hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1
    have := hval.bounds_for_omega
    have := ptr_bounds hval
  all_goals first
    | exact hval
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 2) (by omega)
    | (have hq0 : L.rdBktMeta s.mem (L.bktStride * b) = bp.q b := hrep.bkt_q b hb
       repeat
         first
         | rw [clientResult_rdBktMetaProg]
         | rw [hq0]
       first
       | exact BlockPoolLayout.slabOf_idx_lt hb (hvp_lt.trans_le hq_le)
       | (have : b * L.maxSlabs + L.maxSlabs ≤ L.M * L.maxSlabs :=
            (Nat.succ_mul b L.maxSlabs).symm ▸ Nat.mul_le_mul_right L.maxSlabs hb
          unfold Fits at *
          omega))

private theorem realizesBounded_maybeStartDemoteWrBkt5 :
    RealizesBounded .exact maybeStartDemoteWrBkt5Prog
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (q_b, (r_b, (hd_b, pAct))))) _ =>
        L.Valid w ∧ b < L.M ∧ pAct < L.maxBlks ∧ 1 ≤ q_b ∧
        q_b - 1 < 2 ^ L.ptrBits ∧ r_b + L.K < 2 ^ L.ptrBits ∧ hd_b < 6 * L.K ∧ Fits w (6 * L.K))
      (fun _ _ => 0) := by
  have hbm_w := realizesBounded_wrBktMeta
  realize
  all_goals
    rcases d with ⟨L, ⟨b, ⟨q_b, ⟨r_b, ⟨hd_b, pAct⟩⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨hval, hb, hP, hq1, hq_f, hr_f, hhd_lt, h6K_f⟩ := h
    have := hval.bounds_for_omega
    have hpb := ptr_bounds hval
  all_goals first
    | exact hval
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 2) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 3) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 4) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 4) (by omega)
    | (have : 2 ^ L.ptrBits ≤ 2 ^ w :=
         Nat.pow_le_pow_right (by decide : 0 < 2) hpb.2.2.2.2.2.2.2.1
       have : 11 * L.K ≤ 16 * L.M * L.K :=
         Nat.mul_le_mul_right L.K (Nat.le_trans (by decide) (Nat.le_mul_of_pos_right 16 hval.hM))
       have := Nat.mod_lt (hd_b + 5 * L.K) (by omega : 0 < 6 * L.K)
       unfold Fits at *
       omega)

private theorem realizesBounded_maybeStartDemoteWrites :
    RealizesBounded .exact maybeStartDemoteWritesProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (q_b, (r_b, (hd_b, pAct))))) _ =>
        L.Valid w ∧ b < L.M ∧ pAct < L.maxBlks ∧ 1 ≤ q_b ∧
        q_b - 1 < 2 ^ L.ptrBits ∧ r_b + L.K < 2 ^ L.ptrBits ∧ hd_b < 6 * L.K ∧ Fits w (6 * L.K))
      (fun _ _ => 0) := by
  have h5 := realizesBounded_maybeStartDemoteWrBkt5
  have hbk_w := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨L, ⟨b, ⟨q_b, ⟨r_b, ⟨hd_b, pAct⟩⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨hval, hb, hP, hq1, hq_f, hr_f, hhd_lt, h6K_f⟩ := h
    have := hval.bounds_for_omega
    have hpb := ptr_bounds hval
  all_goals first
    | exact hval
    | exact hb
    | exact hP
    | exact hq1
    | exact hq_f
    | exact hr_f
    | exact hhd_lt
    | exact h6K_f
    | (unfold Fits at *
       omega)

private theorem maybeStartDemoteRead_res {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hrep : BlockPoolRep L bp s.mem) (hb : b < L.M) (hq_pos : 0 < bp.q b) :
    (Memory.spec 0).clientState s (maybeStartDemoteReadProg (L, b)) = s ∧
    (Memory.spec 0).clientResult s (maybeStartDemoteReadProg (L, b)) =
      (bp.q b, (bp.r b, (bp.head b, bp.slabOf b (bp.q b - 1)))) := by
  have hvp_lt : bp.q b - 1 < bp.q b := Nat.sub_lt hq_pos Nat.one_pos
  unfold maybeStartDemoteReadProg
  refine ⟨?_, ?_⟩
  · repeat
      first
      | rw [StateTransitionSpec.clientState_bind, clientState_rdBktMetaProg]
      | rw [StateTransitionSpec.clientState_bind, clientState_rdSlabOfIdxProg]
    exact StateTransitionSpec.clientState_pure ..
  · rw [StateTransitionSpec.clientResult_bind, clientState_rdBktMetaProg,
      clientResult_rdBktMetaProg, hrep.bkt_q b hb]
    rw [StateTransitionSpec.clientResult_bind, clientState_rdBktMetaProg,
      clientResult_rdBktMetaProg, hrep.bkt_r b hb]
    rw [StateTransitionSpec.clientResult_bind, clientState_rdBktMetaProg,
      clientResult_rdBktMetaProg, hrep.bkt_head b hb]
    rw [StateTransitionSpec.clientResult_bind, clientState_rdSlabOfIdxProg,
      clientResult_rdSlabOfIdxProg]
    change (Memory.spec 0).clientResult s
      (pure (bp.q b, (bp.r b, (bp.head b, L.rdSlabOf s.mem b (bp.q b - 1))))) = _
    rw [hrep.bkt_slabOf b hb (bp.q b - 1) hvp_lt]
    exact StateTransitionSpec.clientResult_pure ..

private theorem realizesBounded_maybeStartDemote :
    RealizesBounded .exact maybeStartDemoteProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := Unit)) MaybeStartDemoteMetaPre (fun _ _ => 0) := by
  have hrd := realizesBounded_maybeStartDemoteRead
  have hal := realizesBounded_allocTbFor
  have hwr := realizesBounded_maybeStartDemoteWrites
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc0, hq_pos⟩ := h
  all_goals first
    | exact ⟨bp, hval, hfr, hrep, hcv, hb, hc0, hq_pos⟩
    | exact hval
    | exact hb
    | (obtain ⟨hP_lt, hft_le, hpop, hnew, hq_fit, hr_fit, _, _, _⟩ :=
         maybeStartDemote_setup hval hrep hcv hb hq_pos
       obtain ⟨hrd_st, hrd_res⟩ := maybeStartDemoteRead_res hrep hb hq_pos
       repeat first | rw [hrd_st] | rw [hrd_res]
       have hhd_lt : bp.head b < 6 * L.K :=
         hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
       have hq_le : bp.q b ≤ L.maxSlabs :=
         hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1
       have hr_lt : bp.r b < 6 * L.K :=
         hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
       have := hval.bounds_for_omega
       first
       | exact hfr
       | exact hP_lt
       | exact hft_le
       | exact hpop
       | exact hnew
       | exact hq_fit
       | exact hr_fit
       | exact hhd_lt
       | (unfold Fits at *
          omega))

private def maybeStartBktJobProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let c ← rdBktMetaProg (L, L.bktStride * b + 3)
    if c ≠ 0 then
      pure ()
    else
      let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
      let q_b ← rdBktMetaProg (L, L.bktStride * b)
      let ulen ← Memory.read (L.hdrBase + 1)
      if 5 * L.K ≤ r_b ∧ q_b < L.maxSlabs ∧ 5 ≤ ulen then
        maybeStartPromoteProg (L, b)
      else if 0 < q_b ∧ 2 * r_b ≤ 7 * L.K then
        maybeStartDemoteProg (L, b)
      else
        pure ()

private theorem maybeStartBktJobProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) :
    Memory.FramedTriple w s₀ (maybeStartBktJobProg (L, b)) 55 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.maybeStartBktJob b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hK := hrep.K_eq
  have hms := hrep.maxSlabs_eq
  unfold maybeStartBktJobProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (2 + 53) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq (hrep.bkt_actCode b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega))) (Set.empty_subset _) ?_
  refine Memory.FramedTriple.ite (fun hc => ?_) (fun hc => ?_)
  · unfold BlockPoolState.maybeStartBktJob
    rw [ite_eq_left hc]
    exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl, hwf, hrep,
      BlockPoolLayout.BktMetaOtherFrame.refl L _⟩).mono (by decide) fun _ _ h => h
  · have hc0 : bp.actCode b = 0 := not_not.mp hc
    refine (show Memory.FramedTriple w s₀ _ (2 + (2 + (1 + 48))) L.footprint _ from ?_).mono
      (by decide) fun _ _ h => h
    refine Memory.FramedTriple.call_eq (hrep.bkt_r b hb ▸ ft_rdBktMeta hval hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))) (Set.empty_subset _)
      (Memory.FramedTriple.call_eq (hrep.bkt_q b hb ▸ ft_rdBktMeta hval hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega))) (Set.empty_subset _)
      (Memory.FramedTriple.read_bind (by omega) ?_))
    rw [hrep.hdr_unresLen]
    refine Memory.FramedTriple.ite (fun hp => ?_) (fun hp => ?_)
    · unfold BlockPoolState.maybeStartBktJob
      rw [ite_eq_right hc, ite_eq_left (by rwa [hK, hms])]
      exact (maybeStartPromoteProg_framedTriple hval hwf hfr hrep hcv hb hc0 hp.2.2).mono
        (by decide) fun _ _ h => h
    · refine Memory.FramedTriple.ite (fun hd => ?_) (fun hd => ?_)
      · unfold BlockPoolState.maybeStartBktJob
        rw [ite_eq_right hc, ite_eq_right (by rwa [hK, hms]), ite_eq_left (by rwa [hK])]
        exact maybeStartDemoteProg_framedTriple hval hwf hfr hrep hcv hb hc0 hd.1
      · unfold BlockPoolState.maybeStartBktJob
        rw [ite_eq_right hc, ite_eq_right (by rwa [hK, hms]), ite_eq_right (by rwa [hK])]
        exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl, hwf, hrep,
          BlockPoolLayout.BktMetaOtherFrame.refl L _⟩).mono (by decide) fun _ _ h => h

private def MaybeStartBktJobMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ b < L.M

private theorem realizesBounded_maybeStartBktJob :
    RealizesBounded .exact maybeStartBktJobProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := Unit)) MaybeStartBktJobMetaPre (fun _ _ => 0) := by
  have hbm_r := realizesBounded_rdBktMeta
  have hpr := realizesBounded_maybeStartPromote
  have hdm := realizesBounded_maybeStartDemote
  realize
  all_goals
    clear hbm_r hpr hdm
    rcases d with ⟨L, b⟩
    dsimp only at *
    repeat
      first
      | rw [clientState_rdBktMetaProg] at *
      | rw [clientResult_rdBktMetaProg] at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb⟩ := h
    have := hval.bounds_for_omega
  all_goals first
    | exact hval
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 3) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 0) (by omega)
    | (have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
       have hhf := hval.hfitRegs.1
       have hr_lt : bp.r b < 6 * L.K := hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
       have hq0 : L.rdBktMeta s.mem (L.bktStride * b) = bp.q b := hrep.bkt_q b hb
       have : 12 * L.K ≤ 16 * L.M * L.K :=
         Nat.mul_le_mul_right L.K (Nat.le_trans (by decide) (Nat.le_mul_of_pos_right 16 hval.hM))
       try rw [hrep.bkt_r b hb] at *
       rw [hrep.bkt_actCode b hb] at *
       try rw [hrep.hdr_unresLen] at *
       first
       | exact ⟨by omega, by omega⟩
       | exact ⟨bp, hval, hfr, hrep, hcv, hb, by omega, by omega⟩
       | (unfold Fits at *
          omega))

private theorem bktTickOne_prom_q_lt {w b t : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    (hval : L.Valid w) (hM : bp.M = L.M) (hK : bp.K = L.K) (hms : bp.maxSlabs = L.maxSlabs)
    (hsi : bp.StepInv b t) (hb : b < L.M)
    (hcK : (bp.maybeStartBktJob b).actCode b = L.K) :
    (bp.maybeStartBktJob b).q b < L.maxSlabs := by
  unfold BlockPoolState.maybeStartBktJob at hcK ⊢
  by_cases hc0 : bp.actCode b ≠ 0
  · rw [ite_eq_left hc0] at hcK ⊢
    exact hms ▸ hsi.prom_q_lt (hM ▸ hb) (hK ▸ hcK)
  · rw [ite_eq_right hc0] at hcK ⊢
    have hK64 := hval.hK
    split_ifs at hcK
    · have h1 : (1 : ℕ) = L.K := by simpa [BlockPoolState.maybeStartPromoteState] using hcK
      omega
    · have h2 : 2 * L.K = L.K := by simpa [BlockPoolState.maybeStartDemoteState, hK] using hcK
      omega
    · rw [not_not.mp hc0] at hcK
      omega

/-- Compiled metadata program for `BlockPoolState.bktTickOne`, returning the encoded optional
physical-swap descriptor (`encOptSwap`). -/
def bktTickOneMetaProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, b) => do
    maybeStartBktJobProg (L, b)
    actStepOneProg (L, b)

/-- Unconditional nonzero cost lower bound for `bktTickOneMetaProg`. -/
theorem memoryCost_bktTickOneMetaProg (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (bktTickOneMetaProg x) s := by
  rcases x with ⟨L, b⟩
  unfold bktTickOneMetaProg maybeStartBktJobProg rdBktMetaProg readPackedGenProg
  rw [memoryCost_bind', memoryCost_bind', memoryCost_readPackedProg]
  exact Nat.le_trans (by decide : 1 ≤ 2)
    (Nat.le_trans (Nat.le_add_right 2 _) (Nat.le_add_right _ _))

/-- WordRAM precondition for `realizesBounded_bktTickOneMeta`. -/
@[expose] def BktTickOneMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp t, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.StepInv b t ∧ b < L.M

/-- Framed triple for `bktTickOneMetaProg` with cost `156` and frame `L.footprint`. -/
theorem bktTickOneMetaProg_framedTriple {w b t : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem)
    (hsi : bp.StepInv b t) (hb : b < L.M) :
    Memory.FramedTriple w s₀ (bktTickOneMetaProg (L, b)) 156 L.footprint fun r t' =>
      r = encOptSwap (bp.bktTickOne b).2 ∧ t'.frontier = s₀.frontier ∧
      Memory.WellFormed w t' ∧ BlockPoolRep L (bp.bktTickOne b).1 t'.mem ∧
      L.BktMetaOtherFrame s₀.mem t'.mem := by
  have hbm := hsi.core.maybeStartBktJob_spec (hrep.M_eq ▸ hb)
  have hprom_q := bktTickOne_prom_q_lt hval hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hsi hb
  unfold bktTickOneMetaProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (55 + 92) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call (maybeStartBktJobProg_framedTriple hval hwf hfr hrep hsi.core hb)
    le_rfl fun _ t₁ ⟨_, ft₁, hw₁, hrep₁, hbmo₁⟩ _ => ?_
  have hfr₁ : L.inFrontier t₁.frontier := ft₁ ▸ hfr
  refine (actStepOneProg_framedTriple hval hw₁ hfr₁ hrep₁ hbm.1 hb hprom_q).weaken le_rfl
    fun r t₂ ⟨hr, ft₂, hw₂, hrep₂, hbmo₂⟩ _ => ?_
  exact ⟨hr, ft₂.trans ft₁, hw₂, hrep₂, hbmo₁.trans hbmo₂⟩

/-- Exact bounded realization for `bktTickOneMetaProg`. -/
theorem realizesBounded_bktTickOneMeta :
    RealizesBounded .exact bktTickOneMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) BktTickOneMetaPre (fun _ _ => 0) := by
  have hm := realizesBounded_maybeStartBktJob
  have ha := realizesBounded_actStepOne
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, t, hval, hfr, hrep, hsi, hb⟩ := h
    have hms := (framedTriple_iff_realization.mp
      (maybeStartBktJobProg_framedTriple hval hmem hfr hrep hsi.core hb)).2.2.2
    have hbm := hsi.core.maybeStartBktJob_spec (hrep.M_eq ▸ hb)
    have hprom_q := bktTickOne_prom_q_lt hval hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hsi hb
    first
    | exact ⟨bp, hval, hfr, hrep, hsi.core, hb⟩
    | exact ⟨bp.maybeStartBktJob b, hval, hms.2.1 ▸ hfr, hms.2.2.2.1, hbm.1, hb, hprom_q⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
