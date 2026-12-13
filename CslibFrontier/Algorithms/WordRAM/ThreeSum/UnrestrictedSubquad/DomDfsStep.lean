/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Preliminaries
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Primitives
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.CoordSort
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.DomDfsCode
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.DomDfsInvariant
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Structured

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Linarith

/-!
# `[Chan2008]` Dominance DFS Step and Full Loop Execution Proofs

This module verifies each branch of a single dominance-DFS iteration (`domDfsStepCode`) and
assembles the potential-based termination, exact hit-detection, and step-bound theorem
`exec_domDfsLoopCode` for the full explicit-stack dominance DFS (`domDfsLoopCode`).

## Main results

* `exec_domDfsLoopCode`: starting from an initial coordinate-0 sorted point array `pts0` and
  singleton stack `[⟨0, 0, 2 * I.t, pts0⟩]`, `domDfsLoopCode` halts within
  `chanDomRecCoeff I.t * (2 * I.t) * domPot (ds - 1) (⌈log₂(2 * I.t)⌉) +
   chanDomBSearchCoeff ds * |domFramePairs| + 2`
  instructions, modifies only `chanDfsFootprint`, preserves all context registers `< 18` except
  `zAns`, and sets `zAns = 1` iff `initAns = 1` or some pair matching `π` has a zero-triangle
  middle vertex in `[b0, b0 + ds)`.

## Implementation notes

The proof decomposes a single DFS step into five private case lemmas (`exec_domDfsPopSplitCollect`,
`exec_domDfsStep_recChild`, `exec_domDfsStep_baseCase`, `exec_domDfsStep_emptyCross`,
`exec_domDfsStep_nonEmptyCross`), sharing common slab/matrix parameters via a `section`/`variable`
block. All stack-slot assertions use `StackSlotHolds`, all matrix-workspace separation assumptions
use `MatrixBasesBefore`, and final register preservation in `exec_domDfsLoopCode` delegates
directly to `preserves_domDfsLoopCode`.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM
open ChanDomReg
open scoped Finset

attribute [local wram_arith]
  chanKeyBase chanSortPermBase chanTmpPtsBase chanLevelBase chanStackBase

section DomDfsStep

variable {w bAB bBC bAC M work d b0 ds initAns : ℕ}
variable {I : ZeroTriangleInstance} {π : List ℕ} {xmem : ℕ → ℕ}

private theorem exec_domDfsStep_recChild {c : ℕ} {redPts bluePts : List ℕ}
    {restLR : List DomFrame} {done : Finset (Fin I.t × Fin I.t)} (u₄ : Data 44)
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4))
    (hrec : c + 1 < ds - 1) (hnR_pos : 0 < redPts.length) (hnB_pos : 0 < bluePts.length)
    (hlen_le : (redPts ++ bluePts).length ≤ 2 * I.t)
    (hcross_nd : (redPts ++ bluePts).Nodup)
    (hcross_lt2t : ∀ p ∈ redPts ++ bluePts, p < 2 * I.t)
    (hred_lt : ∀ p ∈ redPts, p < I.t) (hblue_ge : ∀ p ∈ bluePts, I.t ≤ p)
    (hpre_dom : ∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      ∀ r' < c, domCoordKey I M b0 π r' a ≤ domCoordKey I M b0 π r' (I.t + b))
    (hcross_key : ∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      domCoordKey I M b0 π c a ≤ domCoordKey I M b0 π c (I.t + b))
    (hu4_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π u₄)
    (hu4_mod : Modifies (chanDfsFootprint work d I.t) xmem u₄.mem)
    (hu4_cross : Block.HoldsList (chanTmpPtsBase work d I.t) (redPts ++ bluePts) u₄.mem)
    (hu4_c : u₄.regs zCoord = c + 1) (hu4_K : u₄.regs zK = (redPts ++ bluePts).length)
    (hu4_sp : u₄.regs zSp = restLR.length)
    (hu4_sm : ∀ idx (hidx : idx < restLR.length), StackSlotHolds work d I.t idx restLR[idx] u₄.mem)
    (hLR_mono : restLR.Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c))
    (hLR_disj : restLR.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l))
    (hLR_cle : ∀ g ∈ restLR, g.c ≤ c)
    (hu4_LR_val : ∀ g ∈ restLR, DomFrameValid I M work d b0 ds π g u₄.mem)
    (hLR_pdisj : stackPairsDisjoint I b0 ds π restLR)
    (hLR_ddisj : Disjoint done (stackPairs I b0 ds π restLR))
    (hLR_cdisj : Disjoint (stackPairs I b0 ds π restLR)
      (domFramePairs I b0 ds π (redPts ++ bluePts)))
    (hcover : done ∪ (stackPairs I b0 ds π restLR ∪
        domFramePairs I b0 ds π (redPts ++ bluePts)) =
      domFramePairs I b0 ds π (List.range (2 * I.t)))
    (hdone_cdisj : Disjoint done (domFramePairs I b0 ds π (redPts ++ bluePts)))
    (hu4_ans : u₄.regs zAns = 1 ↔ initAns = 1 ∨ ∃ p ∈ done, SlabHasHit I b0 ds p.1 p.2) :
    ∃ y, ExecWithin w domDfsRecChildCode u₄ y
        (90 * (redPts ++ bluePts).length * (Nat.log 2 (redPts ++ bluePts).length + 1) +
          47 * (redPts ++ bluePts).length + 73) ∧
      ∃ fC : DomFrame, fC.c = c + 1 ∧ fC.l = 0 ∧ fC.r = (redPts ++ bluePts).length ∧
        domFramePairs I b0 ds π fC.pts = domFramePairs I b0 ds π (redPts ++ bluePts) ∧
        DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem (restLR ++ [fC], done) y := by
  set crossPts := redPts ++ bluePts
  have hπ_len : π.length ≤ d := (hπ_perm.length_eq.trans List.length_range).trans_le hds_le
  have h3dt : 3 * d * I.t = 3 * (d * I.t) := Nat.mul_assoc 3 d I.t
  have hrec_ub : (c + 1) * (2 * I.t) + crossPts.length ≤ d * (2 * I.t) := by
    have := Nat.mul_le_mul_right (2 * I.t) (show c + 2 ≤ d by omega)
    nlinarith
  have hsp_C_lt : restLR.length < d * I.t := by
    have h1 := domStack_length_le restLR
      (fun g hg => Nat.lt_succ_of_le (hLR_cle g hg))
      (fun g hg => (hu4_LR_val g hg).len_ge)
      (fun g hg => (hu4_LR_val g hg).r_le) hLR_disj
    have ht_pos : 0 < I.t := Nat.lt_of_lt_of_le (by omega)
      (hred_lt _ (List.head_mem (List.ne_nil_of_length_pos hnR_pos)))
    have := Nat.mul_le_mul_right I.t (show c + 2 ≤ d by omega)
    nlinarith
  -- Phase 1: sort `crossPts` on coordinate `c + 1` and push the child frame onto the stack.
  obtain ⟨u₅, hu5_ex, sortedCross, hu5_mod, hu5_hold, hu5_perm, hu5_pw, hu5_reg⟩ :=
    exec_buildCoordKeysAndSortCode (I := I) (M := M) (b0 := b0) (ds := ds) (c := c + 1)
      (sz := crossPts.length) u₄ rfl hu4_ctx.mat hu4_ctx.π_hold hπ_perm hb0_ds hds_le (by omega)
      rfl hlen_le hcross_lt2t hu4_cross hdisj hu4_ctx.rT hu4_ctx.rAB hu4_ctx.rBC hu4_ctx.rM
      hu4_ctx.rTwoM hu4_ctx.rWork hu4_ctx.rD hu4_ctx.rB0 hu4_ctx.rZero hu4_ctx.rOne hu4_ctx.rTwo
      hu4_c hu4_K hfit_val (by fits)
  let l5 {r : Fin 44} (hr : r.val < 26) {v} (h : u₄.regs r = v) := (hu5_reg r hr).trans h
  obtain ⟨y, hy_ex, hy_mod, hym0, hym1, hym2, hy_sp, hy_reg⟩ :=
    exec_domDfsPushCode (rc := zCoord) (rl := zZero) (rr := zK) (sp := restLR.length) u₅
      (by decide) (by decide) (by decide) (l5 (by decide) hu4_ctx.rT) (l5 (by decide) hu4_ctx.rWork)
      (l5 (by decide) hu4_ctx.rD) (l5 (by decide) hu4_ctx.rOne) (l5 (by decide) hu4_sp)
      (l5 (by decide) hu4_c) (l5 (by decide) hu4_ctx.rZero) (l5 (by decide) hu4_K)
      (by fits : Fits w _)
  -- Phase 2: validate the pushed child frame `fC` and re-establish `DomStackInv`.
  let fC : DomFrame := ⟨c + 1, 0, crossPts.length, sortedCross⟩
  have hpairs_fC : domFramePairs I b0 ds π sortedCross = domFramePairs I b0 ds π crossPts :=
    Finset.ext fun p => by simp only [domFramePairs, Finset.mem_filter, hu5_perm.mem_iff]
  have hy_u4_r (r : Fin 44) (hr : r.val < 26) (hne : r ≠ zSp) : y.regs r = u₄.regs r :=
    (hy_reg r hr hne).trans (hu5_reg r hr)
  have hfC_val : DomFrameValid I M work d b0 ds π fC y.mem := by
    refine ⟨hrec, by simp only [fC, crossPts, List.length_append]; omega, hlen_le,
      by simp only [fC, hu5_perm.length_eq, Nat.sub_zero], fun q => ?_,
      hu5_perm.nodup_iff.mpr hcross_nd, fun p hp => hcross_lt2t p (hu5_perm.subset hp),
      hu5_pw, fun a ha haC b hb hbC r' hr' => ?_⟩
    · dsimp only [Block.read, fC]
      have hq : q.val < crossPts.length := hu5_perm.length_eq ▸ q.isLt
      have hlt_sb := chanLevel_add_lt_stackBase (work := work) (d := d)
        (show c + 1 < d by omega) (show 0 + q.val < 2 * I.t by omega)
      have hout : chanLevelBase work d I.t + (c + 1) * (2 * I.t) + q.val <
            chanStackBase work d I.t + 3 * restLR.length ∨
          chanStackBase work d I.t + 3 * restLR.length + 3 ≤
            chanLevelBase work d I.t + (c + 1) * (2 * I.t) + q.val := by omega
      rw [Nat.add_zero, Modifies.block_iff.mp hy_mod _ hout]
      exact hu5_hold q
    · have haRed : a ∈ redPts := (List.mem_append.mp (hu5_perm.subset haC)).resolve_right
        fun h => Nat.not_lt.mpr (hblue_ge a h) ha
      have hbBlue : I.t + b ∈ bluePts := (List.mem_append.mp (hu5_perm.subset hbC)).resolve_left
        fun h => Nat.not_le.mpr (hred_lt (I.t + b) h) (Nat.le_add_right _ _)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr') with hrc | rfl
      · exact hpre_dom a ha haRed b hb hbBlue r' hrc
      · exact hcross_key a ha haRed b hb hbBlue
  have hctx_y : ChanDomCtx I bAB bBC bAC M work d b0 ds π y :=
    hu4_ctx.of_mem_regs_eq (by mem_frame) hdisj hπ_len
      (fun i hi _ => hy_u4_r i (by omega) (fun e => absurd (e ▸ hi) (by decide)))
      (by
        rw [hy_u4_r zAns (by decide) (by decide)]
        exact hu4_ctx.ans_le)
  have hmod_y : Modifies (chanDfsFootprint work d I.t) xmem y.mem := by
    dsimp only [chanDfsFootprint] at hu4_mod ⊢
    mem_frame
  refine ⟨y, (hu5_ex.seq hy_ex).mono (by omega), fC, rfl, rfl, rfl, hpairs_fC,
    ⟨hctx_y, hmod_y, by rw [hy_sp, List.length_append, List.length_singleton],
      fun idx hidx => by
        by_cases hlt : idx < restLR.length
        · simp only [List.getElem_append_left hlt]
          have hm := hu4_sm idx hlt
          have hne (o : ℕ) (ho : o < 3) : y.mem (chanStackBase work d I.t + 3 * idx + o) =
              u₄.mem (chanStackBase work d I.t + 3 * idx + o) := by mem_frame
          exact ⟨(hne 0 (by omega)).trans hm.coord, (hne 1 (by omega)).trans hm.left,
            (hne 2 (by omega)).trans hm.right⟩
        · have heq : idx = restLR.length := by
            simp only [List.length_append, List.length_singleton] at hidx
            omega
          subst heq
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton, fC]
          exact ⟨hym0, hym1, hym2⟩,
      List.pairwise_append.mpr ⟨hLR_mono, List.pairwise_singleton _ _, fun a ha b hb =>
        List.mem_singleton.mp hb ▸ Nat.le_succ_of_le (hLR_cle a ha)⟩,
      List.pairwise_append.mpr ⟨hLR_disj, List.pairwise_singleton _ _, fun a ha b hb hce => by
        rw [List.mem_singleton.mp hb] at hce
        exact absurd hce (Nat.ne_of_lt (Nat.lt_succ_of_le (hLR_cle a ha)))⟩,
      fun g hg => by
        rcases List.mem_append.mp hg with hg | hg
        · refine domFrameValid_of_mem_eq (hu4_LR_val g hg) fun q hq => ?_
          have hgv := hu4_LR_val g hg
          have hqlt : g.l + q < 2 * I.t := by
            have := hgv.pts_len
            have := hgv.r_le
            omega
          have hlt_c1 := chanLevel_add_lt_of_lt (work := work) (d := d)
            (Nat.lt_succ_of_le (hLR_cle g hg)) hqlt
          have hlt_sb := chanLevel_add_lt_stackBase (work := work) (d := d)
            (Nat.lt_of_lt_of_le hgv.c_lt (by omega)) hqlt
          have hout_y : chanLevelBase work d I.t + g.c * (2 * I.t) + g.l + q <
                chanStackBase work d I.t + 3 * restLR.length ∨
              chanStackBase work d I.t + 3 * restLR.length + 3 ≤
                chanLevelBase work d I.t + g.c * (2 * I.t) + g.l + q := by omega
          have hout_u5 : chanLevelBase work d I.t + g.c * (2 * I.t) + g.l + q ∉
              (Block.mk (chanKeyBase work d) (4 * I.t)).footprint ∪
              (Block.mk (chanLevelBase work d I.t + (c + 1) * (2 * I.t))
                crossPts.length).footprint := by
            simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, not_or,
              chanKeyBase, chanLevelBase, Nat.succ_eq_add_one] at hlt_c1 ⊢
            omega
          exact (Modifies.block_iff.mp hy_mod _ hout_y).trans (hu5_mod _ hout_u5)
        · exact List.mem_singleton.mp hg ▸ hfC_val,
      List.pairwise_append.mpr ⟨hLR_pdisj, List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]
        change Disjoint (domFramePairs I b0 ds π a.pts) (domFramePairs I b0 ds π sortedCross)
        rw [hpairs_fC]
        exact hLR_cdisj.mono_left fun p hp => mem_stackPairs_iff.mpr ⟨a, ha, hp⟩⟩,
      by
        simp only [stackPairs_append, stackPairs, Finset.union_empty, fC, hpairs_fC]
        exact Finset.disjoint_union_right.mpr ⟨hLR_ddisj, hdone_cdisj⟩,
      by
        simp only [stackPairs_append, stackPairs, Finset.union_empty, fC, hpairs_fC]
        exact hcover,
      (hy_u4_r zAns (by decide) (by decide)).symm ▸ hu4_ans⟩⟩

private theorem exec_domDfsStep_baseCase {c : ℕ} {redPts bluePts : List ℕ}
    {restLR : List DomFrame} {done : Finset (Fin I.t × Fin I.t)} (u₄ : Data 44)
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4))
    (hc_last : c + 1 = ds - 1)
    (hlen_le : redPts.length + bluePts.length ≤ 2 * I.t)
    (hcross_nd : (redPts ++ bluePts).Nodup)
    (hred_lt : ∀ p ∈ redPts, p < I.t)
    (hblue_ge : ∀ p ∈ bluePts, I.t ≤ p) (hblue_lt : ∀ p ∈ bluePts, p < 2 * I.t)
    (hpre_dom : ∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      ∀ r' < c, domCoordKey I M b0 π r' a ≤ domCoordKey I M b0 π r' (I.t + b))
    (hcross_key : ∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      domCoordKey I M b0 π c a ≤ domCoordKey I M b0 π c (I.t + b))
    (hu4_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π u₄)
    (hu4_mod : Modifies (chanDfsFootprint work d I.t) xmem u₄.mem)
    (hu4_cross : Block.HoldsList (chanTmpPtsBase work d I.t) (redPts ++ bluePts) u₄.mem)
    (hu4_J : u₄.regs zJ = redPts.length) (hu4_K : u₄.regs zK = redPts.length + bluePts.length)
    (hu4_sp : u₄.regs zSp = restLR.length)
    (hu4_sm : ∀ idx (hidx : idx < restLR.length), StackSlotHolds work d I.t idx restLR[idx] u₄.mem)
    (hLR_mono : restLR.Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c))
    (hLR_disj : restLR.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l))
    (hu4_LR_val : ∀ g ∈ restLR, DomFrameValid I M work d b0 ds π g u₄.mem)
    (hLR_pdisj : stackPairsDisjoint I b0 ds π restLR)
    (hLR_ddisj : Disjoint done (stackPairs I b0 ds π restLR))
    (hLR_cdisj : Disjoint (stackPairs I b0 ds π restLR)
      (domFramePairs I b0 ds π (redPts ++ bluePts)))
    (hcover : done ∪ (stackPairs I b0 ds π restLR ∪
        domFramePairs I b0 ds π (redPts ++ bluePts)) =
      domFramePairs I b0 ds π (List.range (2 * I.t)))
    (hu4_ans : u₄.regs zAns = 1 ↔ initAns = 1 ∨ ∃ p ∈ done, SlabHasHit I b0 ds p.1 p.2) :
    ∃ y, ExecWithin w domDfsBaseCaseCode u₄ y
        ((domFramePairs I b0 ds π (redPts ++ bluePts)).card * chanDomBSearchCoeff ds +
          12 * redPts.length + 12) ∧
      DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem
        (restLR, done ∪ domFramePairs I b0 ds π (redPts ++ bluePts)) y := by
  set crossPts := redPts ++ bluePts
  have hπ_len : π.length ≤ d := (hπ_perm.length_eq.trans List.length_range).trans_le hds_le
  -- Phase 1: every red–blue cross pair matches `π` on all `ds - 1` coordinates.
  have hmatch_all : ∀ a (ha : a < I.t), a ∈ redPts → ∀ b (hb : b < I.t), I.t + b ∈ bluePts →
      SlabPairMatches I b0 ds π ⟨a, ha⟩ ⟨b, hb⟩ := fun a ha haR b hb hbB =>
    (slabPairMatches_iff_forall_domCoordKey hπ_perm hb0_ds hu4_ctx.mat.boundAB
        hu4_ctx.mat.boundBC ⟨a, ha⟩ ⟨b, hb⟩).mpr
      fun r' hr' => by
        rcases Nat.lt_or_eq_of_le (by omega : r' ≤ c) with hlt | rfl
        · exact hpre_dom a ha haR b hb hbB r' hlt
        · exact hcross_key a ha haR b hb hbB
  have hmem_cross_pairs (p : Fin I.t × Fin I.t) :
      p ∈ domFramePairs I b0 ds π crossPts ↔ p.1.val ∈ redPts ∧ I.t + p.2.val ∈ bluePts := by
    have hmr : p.1.val ∈ crossPts ↔ p.1.val ∈ redPts :=
      ⟨fun h => (List.mem_append.mp h).resolve_right fun hb => by
        have := hblue_ge _ hb
        omega,
       List.mem_append_left _⟩
    have hmb : I.t + p.2.val ∈ crossPts ↔ I.t + p.2.val ∈ bluePts :=
      ⟨fun h => (List.mem_append.mp h).resolve_left fun hr => by
        have := hred_lt _ hr
        omega,
       List.mem_append_right _⟩
    simp only [domFramePairs, Finset.mem_filter, Finset.mem_univ, true_and, hmr, hmb]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, h2, hmatch_all _ p.1.isLt h1 _ p.2.isLt h2⟩⟩
  -- Phase 2: execute `domDfsBaseCaseCode` and match pair count to `redPts.length * bluePts.length`.
  obtain ⟨y, hy_ex, hy_m, hy_ans_le, hy_ans_iff, hy_reg⟩ :=
    exec_domDfsBaseCaseCode u₄ hu4_ctx.mat hu4_ctx.π_hold hπ_perm hb0_ds hds_le hu4_cross hlen_le
      hred_lt hblue_ge hblue_lt hmatch_all hu4_ctx.rT hu4_ctx.rAB hu4_ctx.rBC hu4_ctx.rAC
      hu4_ctx.rM hu4_ctx.rWork hu4_ctx.rD hu4_ctx.rB0 hu4_ctx.rDs hu4_ctx.rZero hu4_ctx.rOne
      hu4_ctx.rTwo hu4_ctx.rThreeM hu4_J hu4_K hu4_ctx.ans_le hfit_val (by fits) hdisj
  obtain ⟨hred_nd, hblue_nd, _⟩ := List.nodup_append.mp hcross_nd
  have hcross_card : (domFramePairs I b0 ds π crossPts).card = redPts.length * bluePts.length := by
    rw [← List.toFinset_card_of_nodup hred_nd, ← List.toFinset_card_of_nodup hblue_nd,
      ← Finset.card_product]
    refine Finset.card_bij (fun p _ => (p.1.val, I.t + p.2.val))
      (fun p hp => by simpa only [Finset.mem_product, List.mem_toFinset, hmem_cross_pairs] using hp)
      (fun p₁ _ p₂ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h))
        (Fin.ext (by
          have := congrArg Prod.snd h
          dsimp only at this
          omega)))
      fun q hq => by
        simp only [Finset.mem_product, List.mem_toFinset] at hq
        have hbge := hblue_ge _ hq.2
        have hblt := hblue_lt _ hq.2
        exact ⟨(⟨q.1, hred_lt _ hq.1⟩, ⟨q.2 - I.t, by omega⟩),
          (hmem_cross_pairs _).mpr ⟨hq.1, by simpa [Nat.add_sub_cancel' hbge] using hq.2⟩,
          Prod.ext rfl (by
            dsimp only
            omega)⟩
  have hctx_y : ChanDomCtx I bAB bBC bAC M work d b0 ds π y :=
    hu4_ctx.of_mem_regs_eq (fun _ _ => congrFun hy_m _) hdisj hπ_len
      (fun i hi hneA => hy_reg i (by omega) hneA (fun e => absurd (e ▸ hi) (by decide))
        (fun e => absurd (e ▸ hi) (by decide)) (fun e => absurd (e ▸ hi) (by decide))
        (fun e => absurd (e ▸ hi) (by decide)))
      hy_ans_le
  refine ⟨y, hcross_card.symm ▸ hy_ex, hctx_y, hy_m.symm ▸ hu4_mod,
    by rw [hy_reg zSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hu4_sp],
    fun idx hidx => by simpa only [hy_m] using hu4_sm idx hidx, hLR_mono, hLR_disj,
    fun g hg => by simpa only [hy_m] using hu4_LR_val g hg, hLR_pdisj,
    Finset.disjoint_union_left.mpr ⟨hLR_ddisj, hLR_cdisj.symm⟩,
    by
      rw [Finset.union_assoc, Finset.union_comm (domFramePairs I b0 ds π crossPts)]
      exact hcover, ?_⟩
  rw [hy_ans_iff, hu4_ans]
  simp only [Finset.mem_union, Prod.exists, hmem_cross_pairs]
  refine ⟨?_, ?_⟩
  · rintro ((h0 | ⟨a, b, hp, hh⟩) | ⟨a, ha, b, hb, hh⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨a, b, Or.inl hp, hh⟩
    · exact Or.inr ⟨a, b, Or.inr ⟨ha, hb⟩, hh⟩
  · rintro (h0 | ⟨a, b, hp | ⟨ha, hb⟩, hh⟩)
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr ⟨a, b, hp, hh⟩)
    · exact Or.inr ⟨a, ha, b, hb, hh⟩

private theorem exec_domDfsPopSplitCollect
    {rest : List DomFrame} {f : DomFrame} {done : Finset (Fin I.t × Fin I.t)} (x : Data 44)
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4))
    (hinv : DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem (rest ++ [f], done) x)
    (hrestLR_len_le : (f.pushChildren rest).length ≤ d * I.t)
    (hLR_val_x : ∀ g ∈ f.pushChildren rest, DomFrameValid I M work d b0 ds π g x.mem) :
    ∃ u₃, ExecWithin w domDfsPopSplitCollectCode x u₃ (12 * (f.r - f.l) + 79) ∧
      ChanDomCtx I bAB bBC bAC M work d b0 ds π u₃ ∧
      Modifies (chanDfsFootprint work d I.t) xmem u₃.mem ∧
      Block.HoldsList (chanTmpPtsBase work d I.t) (f.crossPts I.t) u₃.mem ∧
      u₃.regs zCoord = f.c ∧ u₃.regs zJ = (f.redPts I.t).length ∧
      u₃.regs zK = (f.redPts I.t).length + (f.bluePts I.t).length ∧
      u₃.regs zSp = (f.pushChildren rest).length ∧
      (∀ idx (hidx : idx < (f.pushChildren rest).length),
        StackSlotHolds work d I.t idx (f.pushChildren rest)[idx] u₃.mem) ∧
      (∀ g ∈ f.pushChildren rest, DomFrameValid I M work d b0 ds π g u₃.mem) ∧
      u₃.regs zAns = x.regs zAns := by
  set mid := f.mid
  set restLR := f.pushChildren rest
  have hf_val := hinv.frames_valid f (List.mem_append_right _ (List.mem_singleton_self _))
  have hsp_eq : x.regs zSp = rest.length + 1 := by simpa using hinv.sp_eq
  have hst_len_le : rest.length + 1 ≤ d * I.t :=
    ((by simp : (rest ++ [f]).length = rest.length + 1) ▸ domStack_length_le (rest ++ [f])
      (fun g hg => (hinv.frames_valid g hg).c_lt)
      (fun g hg => (hinv.frames_valid g hg).len_ge)
      (fun g hg => (hinv.frames_valid g hg).r_le)
      hinv.disj_lvl).trans (Nat.mul_le_mul_right I.t (by omega))
  have hπ_len : π.length ≤ d := (hπ_perm.length_eq.trans List.length_range).trans_le hds_le
  have hinv_mod : Modifies (Block.mk (chanKeyBase work d) _).footprint xmem x.mem := hinv.mod
  have hord : f.l < mid ∧ mid < f.r := by
    have := hf_val.len_ge
    dsimp only [mid, DomFrame.mid]
    omega
  have hfr_le := hf_val.r_le
  -- Phase 1: pop the top frame `f` from the stack.
  have htop_mem : StackSlotHolds work d I.t ((rest.length + 1) - 1) f x.mem := by
    have hm := hinv.stack_mem rest.length (by simp)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hm
    rwa [Nat.add_sub_cancel]
  obtain ⟨u₀, hu0_ex, hu0_m, hu0_sp, hu0_c, hu0_l, hu0_r, hu0_mid, hu0_reg⟩ :=
    exec_domDfsPopCode x (by omega) hinv.ctx.rT hinv.ctx.rWork hinv.ctx.rD hinv.ctx.rOne
      hinv.ctx.rTwo hsp_eq htop_mem.coord htop_mem.left htop_mem.right
      (hfit_addr.of_le (by
        rw [Nat.mul_assoc 3 d I.t]
        omega))
      (hfit_addr.of_le (by wram_omega))
  rw [Nat.add_sub_cancel] at hu0_sp
  have hsm_rest (idx : ℕ) (hidx : idx < rest.length) :
      StackSlotHolds work d I.t idx rest[idx] u₀.mem := by
    have hidx' : idx < (rest ++ [f]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hm := hinv.stack_mem idx hidx'
    simp only [List.getElem_append_left hidx] at hm
    simpa only [hu0_m] using hm
  -- Phase 2: conditionally push the left and right half sub-frames.
  have hfit_2t : Fits w (2 * I.t + 2) := hfit_addr.of_le (by wram_omega)
  have hf_r_le : f.r ≤ 2 * I.t := hf_val.r_le
  have hf_mid_le : f.mid ≤ 2 * I.t := by
    have := hf_val.len_ge
    dsimp only [DomFrame.mid]
    omega
  obtain ⟨u₁, hu1_ex, hu1_mod, hu1_sp, hu1_sm, hu1_reg⟩ :=
    exec_domDfsCondPush (rl := zL) (rr := zMid) (fs := rest) (fNew := f.leftFrame) u₀
      (by decide) (by decide) rfl rfl rfl (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) hu0_sp hu0_c hu0_l hu0_mid hsm_rest (fun _ => by omega) (by fits)
      (hfit_2t.of_le (by
        dsimp only [DomFrame.leftFrame]
        omega))
  obtain ⟨u₂, hu2_ex, hu2_mod, hu2_sp, hu2_sm, hu2_reg⟩ :=
    exec_domDfsCondPush (rl := zMid) (rr := zR) (fs := rest ++ f.leftList) (fNew := f.rightFrame)
      u₁ (by decide) (by decide) rfl rfl rfl (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) hu1_sp (by regs_frame) (by regs_frame) (by regs_frame) hu1_sm
      (fun h2' => by
        have h2'' : f.mid + 1 < f.r := h2'
        have hlen_eq : restLR.length = (rest ++ f.leftList).length + 1 := by
          simp only [restLR, DomFrame.pushChildren, DomFrame.rightList, h2'',
            ↓reduceIte, List.length_append, List.length_singleton]
        omega) (by fits) (hfit_2t.of_le (by
          dsimp only [DomFrame.rightFrame]
          omega))
  -- Phase 3: collect cross pairs into `chanTmpPtsBase`.
  have hf_holds_u2 :
      Block.HoldsList (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l) f.pts u₂.mem :=
    fun q => by
      have hql : q.val < f.pts.length := q.isLt
      have hlt_sb := chanLevel_add_lt_stackBase (work := work) (d := d) (t := I.t)
        (q := f.l + q.val) (Nat.lt_of_lt_of_le hf_val.c_lt (by omega))
        (by
          have := hf_val.pts_len
          omega)
      change u₂.mem (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + q.val) = f.pts[q.val]
      have hmem_eq : u₂.mem (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + q.val) =
          x.mem (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + q.val) := by
        rw [Nat.add_assoc]
        mem_frame
      rw [hmem_eq]
      exact hf_val.holds q
  obtain ⟨u₃, hu3_ex, hu3_mod, hu3_cross, hu3_J, hu3_K, hu3_reg⟩ :=
    exec_domDfsCollectCode u₂ hf_val.pts_len (le_of_lt hord.1) (le_of_lt hord.2) hfr_le
      (Nat.lt_of_lt_of_le hf_val.c_lt (by omega)) hf_holds_u2 (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) (by fits : Fits w _)
  have hfull : ExecWithin w domDfsPopSplitCollectCode x u₃ (12 * (f.r - f.l) + 79) :=
    (hu0_ex.seq (hu1_ex.seq (hu2_ex.seq hu3_ex))).mono (by omega)
  have hu3_pres (i : Fin 44) (hi : i.val < 18) : u₃.regs i = x.regs i :=
    hfull.regs_eq (preserves_domDfsPopSplitCollectCode hi)
  have hu3_ans : u₃.regs zAns = x.regs zAns := hu3_pres zAns (by decide)
  have hctx_u3 : ChanDomCtx I bAB bBC bAC M work d b0 ds π u₃ :=
    hinv.ctx.of_mem_regs_eq (by mem_frame) hdisj hπ_len (fun i hi _ => hu3_pres i hi)
      (hu3_ans.symm ▸ hinv.ctx.ans_le)
  refine ⟨u₃, hfull, hctx_u3,
    by
      dsimp only [chanDfsFootprint]
      mem_frame,
    hu3_cross, by regs_frame, hu3_J, hu3_K, by regs_frame,
    fun idx hidx => by
      have hslot := hu2_sm idx hidx
      exact ⟨(show u₃.mem _ = u₂.mem _ by mem_frame).trans hslot.coord,
        (show u₃.mem _ = u₂.mem _ by mem_frame).trans hslot.left,
        (show u₃.mem _ = u₂.mem _ by mem_frame).trans hslot.right⟩,
    fun g hg => domFrameValid_of_mem_eq (hLR_val_x g hg) fun q hq => by
      have hgv := hLR_val_x g hg
      have hlt_sb := chanLevel_add_lt_stackBase (work := work) (d := d) (t := I.t) (q := g.l + q)
        (Nat.lt_of_lt_of_le hgv.c_lt (by omega))
        (by
          have := hgv.pts_len
          have := hgv.r_le
          omega)
      rw [Nat.add_assoc]
      mem_frame,
    hu3_ans⟩

private theorem domFramePot_split_eq {f : DomFrame} {L R crossPts : List ℕ}
    (hc_lt : f.c < ds - 1) (hlen_ge : f.l + 2 ≤ f.r)
    (hcard : (domFramePairs I b0 ds π f.pts).card =
      (domFramePairs I b0 ds π L).card + (domFramePairs I b0 ds π R).card +
        (domFramePairs I b0 ds π crossPts).card) :
    domFramePot I b0 ds π f =
      chanDomRecCoeff I.t * (f.r - f.l) +
      chanDomRecCoeff I.t * (f.r - f.l) *
        domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) +
      chanDomRecCoeff I.t * (f.r - f.l) *
        domPot (ds - 1 - (f.c + 1)) (Nat.clog 2 (f.r - f.l)) +
      chanDomBSearchCoeff ds *
        ((domFramePairs I b0 ds π L).card + (domFramePairs I b0 ds π R).card) +
      chanDomBSearchCoeff ds * (domFramePairs I b0 ds π crossPts).card := by
  have hpot_rec : 1 + domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) +
      domPot (ds - 1 - (f.c + 1)) (Nat.clog 2 (f.r - f.l)) =
      domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l)) := by
    have h1 : ds - 1 - f.c = (ds - 1 - (f.c + 1)) + 1 := by omega
    have h2 : Nat.clog 2 (f.r - f.l) = (Nat.clog 2 (f.r - f.l) - 1) + 1 := by
      have := Nat.clog_pos Nat.one_lt_two (by omega : 1 < f.r - f.l)
      omega
    rw [h1, h2, Nat.add_sub_cancel]
    simp only [domPot]
  dsimp only [domFramePot]
  rw [hcard, ← hpot_rec]
  ring

private theorem exec_domDfsStep_emptyCross {redPts bluePts : List ℕ}
    {restLR : List DomFrame} {done : Finset (Fin I.t × Fin I.t)} (u₃ : Data 44)
    (hπ_len : π.length ≤ d)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hcross_ne : ¬(0 < redPts.length ∧ 0 < bluePts.length))
    (hred_lt : ∀ p ∈ redPts, p < I.t) (hblue_ge : ∀ p ∈ bluePts, I.t ≤ p)
    (hu3_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π u₃)
    (hu3_mod : Modifies (chanDfsFootprint work d I.t) xmem u₃.mem)
    (hu3_J : u₃.regs zJ = redPts.length) (hu3_K : u₃.regs zK = redPts.length + bluePts.length)
    (hu3_sp : u₃.regs zSp = restLR.length)
    (hu3_sm : ∀ idx (hidx : idx < restLR.length), StackSlotHolds work d I.t idx restLR[idx] u₃.mem)
    (hLR_mono : restLR.Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c))
    (hLR_disj : restLR.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l))
    (hu3_LR_val : ∀ g ∈ restLR, DomFrameValid I M work d b0 ds π g u₃.mem)
    (hLR_pdisj : stackPairsDisjoint I b0 ds π restLR)
    (hLR_ddisj : Disjoint done (stackPairs I b0 ds π restLR))
    (hcover : done ∪ (stackPairs I b0 ds π restLR ∪
        domFramePairs I b0 ds π (redPts ++ bluePts)) =
      domFramePairs I b0 ds π (List.range (2 * I.t)))
    (hu3_ans : u₃.regs zAns = 1 ↔ initAns = 1 ∨ ∃ p ∈ done, SlabHasHit I b0 ds p.1 p.2) :
    domFramePairs I b0 ds π (redPts ++ bluePts) = ∅ ∧
    WP w (ram[
      if zZero < zJ then [
        if zJ < zK then [
          zCoord ← zCoord + zOne;
          if zCoord < zMCoord then [ ⟪domDfsRecChildCode⟫ ]
          else [ ⟪domDfsBaseCaseCode⟫ ] ]
        else [ zS0 ← zS0 ] ]
      else [ zS0 ← zS0 ] ] : Code .standard 44) u₃ fun y steps =>
      steps ≤ 4 ∧ DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem (restLR, done) y := by
  have hcross_empty : domFramePairs I b0 ds π (redPts ++ bluePts) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    simp only [domFramePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hp1_mem, hp2_mem, _⟩ := hp
    have hp1 : p.1.val ∈ redPts := (List.mem_append.mp hp1_mem).resolve_right
      fun hb => by
        have := hblue_ge _ hb
        omega
    have hp2 : I.t + p.2.val ∈ bluePts := (List.mem_append.mp hp2_mem).resolve_left
      fun hr => by
        have := hred_lt _ hr
        omega
    rcases not_and_or.mp hcross_ne with h0 | h0
    · exact absurd (List.length_pos_of_mem hp1) (by omega)
    · exact absurd (List.length_pos_of_mem hp2) (by omega)
  refine ⟨hcross_empty, WP.mono' (Q := fun y t => t ≤ 4 ∧ y = u₃.set zS0 (u₃.regs zS0)) ?_
    fun y t _ ⟨ht_le, hy_eq⟩ => ⟨ht_le, ?_⟩⟩
  · by_cases hR0 : 0 < redPts.length
    · have hB0 : bluePts.length = 0 := by omega
      wram_exec [hu3_ctx.rZero, hu3_J, hu3_K, hR0, hB0]
      exact rfl
    · wram_exec [hu3_ctx.rZero, hu3_J, hR0]
      exact rfl
  · subst hy_eq
    have hans_eq : (u₃.set zS0 (u₃.regs zS0)).regs zAns = u₃.regs zAns := by regs_frame
    have hctx' : ChanDomCtx I bAB bBC bAC M work d b0 ds π (u₃.set zS0 (u₃.regs zS0)) :=
      hu3_ctx.of_mem_regs_eq (fun _ _ => rfl) hdisj hπ_len
        (fun i hi _ => by
          have hne : i ≠ zS0 := ne_of_lt_26_le (by omega) (by decide)
          simp only [Data.set_regs, Function.update_of_ne hne])
        (hans_eq.symm ▸ hu3_ctx.ans_le)
    exact ⟨hctx', hu3_mod, by wram_simp [hu3_sp], hu3_sm, hLR_mono, hLR_disj, hu3_LR_val,
      hLR_pdisj, hLR_ddisj, by rwa [hcross_empty, Finset.union_empty] at hcover,
      hans_eq.symm ▸ hu3_ans⟩

private theorem exec_domDfsStep_nonEmptyCross {redPts bluePts : List ℕ}
    {rest restLR : List DomFrame} {f : DomFrame} {done : Finset (Fin I.t × Fin I.t)} (u₃ : Data 44)
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4))
    (hc_lt : f.c < ds - 1) (hlen_ge : f.l + 2 ≤ f.r) (hr_le : f.r ≤ 2 * I.t)
    (hnR_pos : 0 < redPts.length) (hnB_pos : 0 < bluePts.length)
    (hred_len : redPts.length ≤ f.mid - f.l)
    (hcross_le_sz : (redPts ++ bluePts).length ≤ f.r - f.l)
    (hcross_nd : (redPts ++ bluePts).Nodup)
    (hred_lt : ∀ p ∈ redPts, p < I.t)
    (hblue_ge : ∀ p ∈ bluePts, I.t ≤ p) (hblue_lt : ∀ p ∈ bluePts, p < 2 * I.t)
    (hpre_dom : ∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      ∀ r' < f.c, domCoordKey I M b0 π r' a ≤ domCoordKey I M b0 π r' (I.t + b))
    (hcross_key : ∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      domCoordKey I M b0 π f.c a ≤ domCoordKey I M b0 π f.c (I.t + b))
    (hu3_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π u₃)
    (hu3_mod : Modifies (chanDfsFootprint work d I.t) xmem u₃.mem)
    (hu3_cross : Block.HoldsList (chanTmpPtsBase work d I.t) (redPts ++ bluePts) u₃.mem)
    (hu3_c : u₃.regs zCoord = f.c) (hu3_J : u₃.regs zJ = redPts.length)
    (hu3_K : u₃.regs zK = redPts.length + bluePts.length) (hu3_sp : u₃.regs zSp = restLR.length)
    (hu3_sm : ∀ idx (hidx : idx < restLR.length), StackSlotHolds work d I.t idx restLR[idx] u₃.mem)
    (hLR_mono : restLR.Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c))
    (hLR_disj : restLR.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l))
    (hLR_cle : ∀ g ∈ restLR, g.c ≤ f.c)
    (hu3_LR_val : ∀ g ∈ restLR, DomFrameValid I M work d b0 ds π g u₃.mem)
    (hLR_pdisj : stackPairsDisjoint I b0 ds π restLR)
    (hLR_ddisj : Disjoint done (stackPairs I b0 ds π restLR))
    (hLR_cdisj : Disjoint (stackPairs I b0 ds π restLR)
      (domFramePairs I b0 ds π (redPts ++ bluePts)))
    (hdone_cdisj : Disjoint done (domFramePairs I b0 ds π (redPts ++ bluePts)))
    (hcover : done ∪ (stackPairs I b0 ds π restLR ∪
        domFramePairs I b0 ds π (redPts ++ bluePts)) =
      domFramePairs I b0 ds π (List.range (2 * I.t)))
    (hu3_ans : u₃.regs zAns = 1 ↔ initAns = 1 ∨ ∃ p ∈ done, SlabHasHit I b0 ds p.1 p.2)
    (hpot_budget :
      domStackPot I b0 ds π restLR +
        chanDomRecCoeff I.t * (f.r - f.l) +
        chanDomRecCoeff I.t * (f.r - f.l) *
          domPot (ds - 1 - (f.c + 1)) (Nat.clog 2 (f.r - f.l)) +
        chanDomBSearchCoeff ds * (domFramePairs I b0 ds π (redPts ++ bluePts)).card ≤
      domStackPot I b0 ds π (rest ++ [f])) :
    WP w (ram[
      if zZero < zJ then [
        if zJ < zK then [
          zCoord ← zCoord + zOne;
          if zCoord < zMCoord then [ ⟪domDfsRecChildCode⟫ ]
          else [ ⟪domDfsBaseCaseCode⟫ ] ]
        else [ zS0 ← zS0 ] ]
      else [ zS0 ← zS0 ] ] : Code .standard 44) u₃ fun y steps =>
      ∃ st', DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem st' y ∧
        steps + (12 * (f.r - f.l) + 79) + 2 + domStackPot I b0 ds π st'.1 ≤
          domStackPot I b0 ds π (rest ++ [f]) := by
  let Brec := chanDomRecCoeff I.t
  let Cbs := chanDomBSearchCoeff ds
  have hπ_len : π.length ≤ d := (hπ_perm.length_eq.trans List.length_range).trans_le hds_le
  have hfit_c1 : Fits w (f.c + 1) := hfit_addr.of_le (by wram_omega)
  have hJK_lt : redPts.length < redPts.length + bluePts.length := by omega
  have hu4_ans_eq : (u₃.set zCoord (f.c + 1)).regs zAns = u₃.regs zAns := by regs_frame
  have hu4_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π (u₃.set zCoord (f.c + 1)) :=
    hu3_ctx.of_mem_regs_eq (fun _ _ => rfl) hdisj hπ_len
      (fun i hi _ => by
        have hne : i ≠ zCoord := fun e => absurd (e ▸ hi) (by decide)
        simp only [Data.set_regs, Function.update_of_ne hne])
      (hu4_ans_eq.symm ▸ hu3_ctx.ans_le)
  have hu4_ans : (u₃.set zCoord (f.c + 1)).regs zAns = 1 ↔
      initAns = 1 ∨ ∃ p ∈ done, SlabHasHit I b0 ds p.1 p.2 :=
    hu4_ans_eq.symm ▸ hu3_ans
  have hcross_le_2t : (redPts ++ bluePts).length ≤ 2 * I.t :=
    hcross_le_sz.trans ((Nat.sub_le _ _).trans hr_le)
  -- Dispatch between recursive coordinate advance (`f.c + 1 < ds - 1`) and base-case leaf sweep.
  by_cases hrec : f.c + 1 < ds - 1
  · wram_exec [hu3_c, hu3_ctx.rZero, hu3_ctx.rOne, hu3_J, hu3_K, hu3_ctx.rMCoord, hnR_pos,
      hJK_lt, hfit_c1, hrec]
    refine WP.of_spec (exec_domDfsStep_recChild (u₃.set zCoord (f.c + 1)) hπ_perm hb0_ds hds_le
      hdisj hfit_val hfit_addr hrec hnR_pos hnB_pos hcross_le_2t hcross_nd
      (fun p hp => (List.mem_append.mp hp).elim
        (fun h => by
          have := hred_lt p h
          omega)
        (hblue_lt p))
      hred_lt hblue_ge hpre_dom hcross_key hu4_ctx hu3_mod hu3_cross (by wram_simp)
      (by wram_simp [hu3_K, List.length_append]) (by wram_simp [hu3_sp])
      hu3_sm hLR_mono hLR_disj hLR_cle hu3_LR_val hLR_pdisj hLR_ddisj hLR_cdisj hcover hdone_cdisj
      hu4_ans) ?_
    rintro y ⟨fC, hfCc, hfCl, hfCr, hfCp, hinv'⟩
    refine ⟨(restLR ++ [fC], done), hinv', ?_⟩
    have hfC_pot : domFramePot I b0 ds π fC ≤
        Brec * (f.r - f.l) * domPot (ds - 1 - (f.c + 1)) (Nat.clog 2 (f.r - f.l)) +
          Cbs * (domFramePairs I b0 ds π (redPts ++ bluePts)).card := by
      simp only [domFramePot, hfCc, hfCl, hfCr, Nat.sub_zero, hfCp]
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left Brec hcross_le_sz)
        (domPot_mono_right (rem := ds - 1 - (f.c + 1)) (Nat.clog_mono_right 2 hcross_le_sz))
      dsimp only [Brec, Cbs] at h1 ⊢
      omega
    have hstep_le : (90 * (redPts ++ bluePts).length * (Nat.log 2 (redPts ++ bluePts).length + 1) +
        47 * (redPts ++ bluePts).length + 73) + 4 + (12 * (f.r - f.l) + 79) + 2 ≤
        Brec * (f.r - f.l) := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 90 hcross_le_sz)
        (Nat.add_le_add_right (Nat.log_mono_right (b := 2) hcross_le_2t) 1)
      have h2 : Brec * (f.r - f.l) = 90 * (f.r - f.l) * (Nat.log 2 (2 * I.t) + 1) +
          150 * (f.r - f.l) := by
        dsimp only [Brec, chanDomRecCoeff]
        ring
      have hge2 : 2 ≤ f.r - f.l := Nat.le_sub_of_add_le' hlen_ge
      linarith
    have hpot_lhs : domStackPot I b0 ds π (restLR ++ [fC]) =
        domStackPot I b0 ds π restLR + domFramePot I b0 ds π fC := by
      simp only [domStackPot, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
    rw [hpot_lhs]
    dsimp only [Brec, Cbs] at hfC_pot hstep_le ⊢
    linarith [hpot_budget, hfC_pot, hstep_le]
  · wram_exec [hu3_c, hu3_ctx.rZero, hu3_ctx.rOne, hu3_J, hu3_K, hu3_ctx.rMCoord, hnR_pos,
      hJK_lt, hfit_c1, hrec]
    refine WP.of_spec (exec_domDfsStep_baseCase (u₃.set zCoord (f.c + 1)) hπ_perm hb0_ds hds_le
      hdisj hfit_val hfit_addr (by omega)
      (by
        rw [← List.length_append]
        exact hcross_le_2t)
      hcross_nd hred_lt hblue_ge hblue_lt hpre_dom hcross_key hu4_ctx hu3_mod hu3_cross
      (by wram_simp [hu3_J]) (by wram_simp [hu3_K]) (by wram_simp [hu3_sp]) hu3_sm hLR_mono
      hLR_disj hu3_LR_val hLR_pdisj hLR_ddisj hLR_cdisj hcover hu4_ans) ?_
    rintro y hinv'
    refine ⟨(restLR, done ∪ domFramePairs I b0 ds π (redPts ++ bluePts)), hinv', ?_⟩
    have hBrec_ge : 150 * (f.r - f.l) ≤ Brec * (f.r - f.l) :=
      Nat.mul_le_mul_right _ (by
        dsimp only [Brec, chanDomRecCoeff]
        omega)
    have hred_le_sz : redPts.length ≤ f.r - f.l :=
      hred_len.trans (Nat.sub_le_sub_right (by dsimp only [DomFrame.mid]; omega) _)
    have hge2 : 2 ≤ f.r - f.l := Nat.le_sub_of_add_le' hlen_ge
    have hp0 : 0 ≤ Brec * (f.r - f.l) *
        domPot (ds - 1 - (f.c + 1)) (Nat.clog 2 (f.r - f.l)) := Nat.zero_le _
    dsimp only [Brec, Cbs] at hBrec_ge hpot_budget hp0 ⊢
    rw [Nat.mul_comm (domFramePairs I b0 ds π (redPts ++ bluePts)).card]
    linarith [hpot_budget, hBrec_ge, hred_le_sz, hge2, hp0]

private theorem exec_domDfsStepCode
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4))
    (st : List DomFrame × Finset (Fin I.t × Fin I.t)) (x : Data 44)
    (hinv : DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem st x)
    (hcond : (Cond.lt zZero zSp).Holds x) :
    ∃ st' y steps, ExecWithin w domDfsStepCode x y steps ∧
      DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem st' y ∧
      steps + 2 + domStackPot I b0 ds π st'.1 ≤ domStackPot I b0 ds π st.1 := by
  have hne_nil : st.1 ≠ [] := List.ne_nil_of_length_pos (by
    simpa only [Cond.holds_lt, hinv.ctx.rZero, hinv.sp_eq] using hcond)
  set rest := st.1.dropLast
  set f := st.1.getLast hne_nil
  have hst_eq : st.1 = rest ++ [f] := (List.dropLast_append_getLast hne_nil).symm
  have hf_val := hinv.frames_valid f (List.getLast_mem hne_nil)
  have hπ_len : π.length ≤ d := (hπ_perm.length_eq.trans List.length_range).trans_le hds_le
  set restLR := f.pushChildren rest
  -- Phase 1: decompose the popped frame and run `domDfsPopSplitCollectCode`.
  have hsplit := domDfsStep_restLR_props hπ_perm hb0_ds hinv.ctx.mat.boundAB hinv.ctx.mat.boundBC
    hf_val (fun g hg => hinv.frames_valid g (hst_eq ▸ List.mem_append_left _ hg))
    (hst_eq ▸ hinv.mono_c) (hst_eq ▸ hinv.disj_lvl) (hst_eq ▸ hinv.pairs_disj)
    (hst_eq ▸ hinv.done_disj)
  have hrestLR_len_le : restLR.length ≤ d * I.t :=
    (domStack_length_le restLR
      (fun g hg => (hsplit.framesValid g hg).c_lt)
      (fun g hg => (hsplit.framesValid g hg).len_ge)
      (fun g hg => (hsplit.framesValid g hg).r_le)
      hsplit.disjLvl).trans (Nat.mul_le_mul_right I.t (by omega))
  obtain ⟨u₃, hu3_ex, hu3_ctx, hu3_mod_all, hu3_cross, hu3_c, hu3_J, hu3_K, hu3_sp, hu3_sm,
      hu3_LR_val, hu3_ans⟩ :=
    exec_domDfsPopSplitCollect x hπ_perm hb0_ds hds_le hdisj hfit_addr
      ((Prod.ext hst_eq rfl : st = (rest ++ [f], st.2)) ▸ hinv) hrestLR_len_le hsplit.framesValid
  -- Phase 2: establish length/range bounds on `redPts`, `bluePts`, and the potential budget.
  have hred_len : (f.redPts I.t).length ≤ f.mid - f.l :=
    (List.length_filter_le _ _).trans (by simp [List.length_take, hf_val.pts_len])
  have hcross_le_sz : (f.crossPts I.t).length ≤ f.r - f.l := by
    have hblue_len : (f.bluePts I.t).length ≤ f.r - f.mid := (List.length_filter_le _ _).trans (by
      simp only [List.length_drop, hf_val.pts_len]
      have := hf_val.len_ge
      dsimp only [DomFrame.mid]
      omega)
    have hmid_le : f.l ≤ f.mid ∧ f.mid ≤ f.r := by
      have := hf_val.len_ge
      dsimp only [DomFrame.mid]
      omega
    simp only [DomFrame.crossPts, List.length_append]
    omega
  have hred_lt : ∀ p ∈ f.redPts I.t, p < I.t := fun p hp =>
    of_decide_eq_true (List.mem_filter.mp hp).2
  have hblue_ge : ∀ p ∈ f.bluePts I.t, I.t ≤ p := fun p hp => by
    have h1 := List.mem_filter.mp hp
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h1
    exact Nat.le_of_not_lt h1.2
  have hblue_lt : ∀ p ∈ f.bluePts I.t, p < 2 * I.t := fun p hp =>
    hf_val.lt_two_t p (List.mem_of_mem_drop (List.mem_filter.mp hp).1)
  have hcover : st.2 ∪ (stackPairs I b0 ds π restLR ∪
        domFramePairs I b0 ds π (f.crossPts I.t)) =
      domFramePairs I b0 ds π (List.range (2 * I.t)) := by
    rw [← hsplit.stackPairsEq, ← hst_eq]
    exact hinv.pairs_cover
  have hpot_budget :
      domStackPot I b0 ds π restLR + chanDomRecCoeff I.t * (f.r - f.l) +
        chanDomRecCoeff I.t * (f.r - f.l) *
          domPot (ds - 1 - (f.c + 1)) (Nat.clog 2 (f.r - f.l)) +
        chanDomBSearchCoeff ds * (domFramePairs I b0 ds π (f.crossPts I.t)).card ≤
      domStackPot I b0 ds π (rest ++ [f]) := by
    have h3 := domFramePot_split_eq (I := I) (b0 := b0) (ds := ds) (π := π)
      hf_val.c_lt hf_val.len_ge hsplit.cardSplit
    simp only [domStackPot, restLR, DomFrame.pushChildren, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    rw [h3]
    have hhalf := hsplit.halfPotLe
    omega
  -- Phase 3: dispatch on whether cross pairs are nonempty.
  suffices h : WP w (ram[
      if zZero < zJ then [
        if zJ < zK then [
          zCoord ← zCoord + zOne;
          if zCoord < zMCoord then [ ⟪domDfsRecChildCode⟫ ]
          else [ ⟪domDfsBaseCaseCode⟫ ] ]
        else [ zS0 ← zS0 ] ]
      else [ zS0 ← zS0 ] ] : Code .standard 44) u₃ fun y steps =>
      ∃ st', DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem st' y ∧
        steps + (12 * (f.r - f.l) + 79) + 2 + domStackPot I b0 ds π st'.1 ≤
          domStackPot I b0 ds π (rest ++ [f]) by
    obtain ⟨y, steps, he, st', hinv', hpot⟩ := h
    refine ⟨st', y, (12 * (f.r - f.l) + 79) + steps, hu3_ex.seq he, hinv', ?_⟩
    rw [hst_eq]
    omega
  by_cases hcross_ne : 0 < (f.redPts I.t).length ∧ 0 < (f.bluePts I.t).length
  · exact exec_domDfsStep_nonEmptyCross u₃ hπ_perm hb0_ds hds_le hdisj hfit_val hfit_addr
      hf_val.c_lt hf_val.len_ge hf_val.r_le hcross_ne.1 hcross_ne.2 hred_len hcross_le_sz
      hsplit.crossNodup hred_lt hblue_ge hblue_lt
      (fun a ha haR b hb hbB r' hr' => hf_val.pre_dom a ha
        (List.mem_of_mem_take (List.mem_of_mem_filter haR)) b hb
        (List.mem_of_mem_drop (List.mem_of_mem_filter hbB)) r' hr')
      hsplit.crossKeyLe hu3_ctx hu3_mod_all hu3_cross hu3_c hu3_J hu3_K hu3_sp hu3_sm
      hsplit.monoC hsplit.disjLvl hsplit.coordLe hu3_LR_val hsplit.pairsDisj hsplit.doneDisj
      hsplit.crossDisj
      (Finset.disjoint_union_right.mp (hsplit.stackPairsEq ▸ hst_eq ▸ hinv.done_disj)).2 hcover
      (by
        rw [hu3_ans]
        exact hinv.ans_iff) hpot_budget
  · obtain ⟨_, hwp⟩ := exec_domDfsStep_emptyCross u₃ hπ_len hdisj hcross_ne hred_lt hblue_ge
      hu3_ctx hu3_mod_all hu3_J hu3_K hu3_sp hu3_sm hsplit.monoC hsplit.disjLvl hu3_LR_val
      hsplit.pairsDisj hsplit.doneDisj hcover (by
        rw [hu3_ans]
        exact hinv.ans_iff)
    refine WP.mono hwp fun y steps ⟨ht_le, hinv'⟩ => ⟨(restLR, st.2), hinv', ?_⟩
    dsimp only
    have hBrec_ge : 150 * (f.r - f.l) ≤ chanDomRecCoeff I.t * (f.r - f.l) :=
      Nat.mul_le_mul_right _ (by
        dsimp only [chanDomRecCoeff]
        omega)
    have := hf_val.len_ge
    omega

end DomDfsStep

/-- Full execution specification for `domDfsLoopCode`: starting from coordinate-0 sorted points
`pts0` and singleton stack `[⟨0, 0, 2 * I.t, pts0⟩]`, the DFS empties its stack within the
potential bound and detects every zero-weight triangle hit among pairs matching `π`. -/
theorem exec_domDfsLoopCode {w bAB bBC bAC M work d b0 ds : ℕ}
    {I : ZeroTriangleInstance} {π pts0 : List ℕ} (x : Data 44)
    (hctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π x)
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hds_ge2 : 2 ≤ ds) (ht_pos : 1 ≤ I.t)
    (hpts0_hold : Block.HoldsList (chanLevelBase work d I.t) pts0 x.mem)
    (hpts0_perm : pts0.Perm (List.range (2 * I.t)))
    (hpts0_pw : pts0.Pairwise (fun p q => domCoordKey I M b0 π 0 p ≤ domCoordKey I M b0 π 0 q))
    (hsp1 : x.regs zSp = 1)
    (hs0 : x.mem (chanStackBase work d I.t) = 0)
    (hs1 : x.mem (chanStackBase work d I.t + 1) = 0)
    (hs2 : x.mem (chanStackBase work d I.t + 2) = 2 * I.t)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4)) :
    ∃ y, ExecWithin w domDfsLoopCode x y
        (chanDomRecCoeff I.t * (2 * I.t) * domPot (ds - 1) (Nat.clog 2 (2 * I.t)) +
          chanDomBSearchCoeff ds *
            (domFramePairs I b0 ds π (List.range (2 * I.t))).card + 2) ∧
      ChanDomCtx I bAB bBC bAC M work d b0 ds π y ∧
      Modifies (chanDfsFootprint work d I.t) x.mem y.mem ∧
      (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨
        ∃ p ∈ domFramePairs I b0 ds π (List.range (2 * I.t)), SlabHasHit I b0 ds p.1 p.2) ∧
      ∀ i : Fin 44, i.val < 18 → i ≠ zAns → y.regs i = x.regs i := by
  let f0 : DomFrame := ⟨0, 0, 2 * I.t, pts0⟩
  have hf0_pairs :
      domFramePairs I b0 ds π pts0 = domFramePairs I b0 ds π (List.range (2 * I.t)) := by
    ext p
    simp only [domFramePairs, Finset.mem_filter, hpts0_perm.mem_iff]
  have hf0_val : DomFrameValid I M work d b0 ds π f0 x.mem :=
    ⟨by
        dsimp only [f0]
        omega,
      by
        dsimp only [f0]
        omega,
      le_rfl,
      by
        dsimp only [f0]
        rw [hpts0_perm.length_eq, List.length_range]
        omega,
      by simpa [f0] using hpts0_hold, hpts0_perm.nodup_iff.mpr List.nodup_range,
      fun p hp => List.mem_range.mp (hpts0_perm.subset hp), hpts0_pw,
      fun _ _ _ _ _ _ r' hr' => by
        dsimp only [f0] at hr'
        omega⟩
  have hinit : DomStackInv I bAB bBC bAC M work d b0 ds (x.regs zAns) π x.mem ([f0], ∅) x :=
    ⟨hctx, Modifies.refl _ _, by simp [hsp1], fun idx hidx => by
      have hi0 : idx = 0 := by
        simp only [List.length_singleton] at hidx
        omega
      subst hi0
      exact ⟨by simpa [f0] using hs0, by simpa [f0] using hs1, by simpa [f0] using hs2⟩,
      by simp, by simp,
      fun g hg => by
        rw [List.mem_singleton.mp hg]
        exact hf0_val,
      by simp [stackPairsDisjoint], by simp,
      by simp [stackPairs, f0, hf0_pairs], by simp⟩
  obtain ⟨y, hy_ex, ⟨st', hinv'⟩, hstop⟩ := loop_pot_state_spec
    (DomStackInv I bAB bBC bAC M work d b0 ds (x.regs zAns) π x.mem)
    (fun st => domStackPot I b0 ds π st.1)
    (exec_domDfsStepCode hπ_perm hb0_ds hds_le hdisj hfit_val hfit_addr) hinit
  have hnil : st'.1 = [] := by
    simp only [Cond.holds_lt, hinv'.ctx.rZero, hinv'.sp_eq, not_lt, Nat.le_zero] at hstop
    exact List.eq_nil_of_length_eq_zero hstop
  have hdone_eq : st'.2 = domFramePairs I b0 ds π (List.range (2 * I.t)) := by
    have hcov := hinv'.pairs_cover
    rw [hnil] at hcov
    simpa [stackPairs] using hcov
  have hpot0 : domStackPot I b0 ds π [f0] =
      chanDomRecCoeff I.t * (2 * I.t) * domPot (ds - 1) (Nat.clog 2 (2 * I.t)) +
        chanDomBSearchCoeff ds * (domFramePairs I b0 ds π (List.range (2 * I.t))).card := by
    simp [domStackPot, domFramePot, f0, hf0_pairs]
  rw [hpot0] at hy_ex
  exact ⟨y, hy_ex, hinv'.ctx, hinv'.mod, hdone_eq ▸ hinv'.ans_iff,
    fun i hi hne => hy_ex.regs_eq (preserves_domDfsLoopCode hi hne)⟩

end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
