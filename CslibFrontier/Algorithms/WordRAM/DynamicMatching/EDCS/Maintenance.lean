/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Ring

/-!
# Lazy-Scan EDCS Maintenance Subroutines on the Word RAM

This module compiles and verifies the lazy-scan Edge-Degree Constrained Subgraph (EDCS)
maintenance subroutines on the Word RAM: inserting and deleting edges from `H` (`addToHCode`,
`removeFromHCode`), draining overfull-vertex queues (`overfullScanSideCode`), lazy incident-list
scans (`scanGEdgesSideCode`), and the full outer maintenance loop (`maintainCode`) with exact
integer potential accounting against `memPotMaint`.

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.MaintMod`, `MaintFrame`: memory footprint and
  frame preservation predicate for EDCS subgraph maintenance routines.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.addToHCode`: Word-RAM routine inserting an alive
  edge into `H` and queuing both endpoints onto the overfull stacks.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.removeFromHCode`: Word-RAM routine removing an
  edge from `H` and conditionally queuing endpoints onto the lazy-scan stacks.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.maintainCode`: outer lazy-scan EDCS maintenance
  loop draining all four work stacks.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_addToHCode`: execution, frame, invariant,
  and potential bound for `addToHCode`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_removeFromHCode`: execution, frame,
  invariant, and potential bound for `removeFromHCode`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_maintainCode`: termination, invariant
  restoration, empty-stack postcondition, and amortized potential bound for `maintainCode`.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.DataStructure

attribute [local wram_arith] Params.space Params.wordBound
  sBeta sBetaScan sGamma sBump sFreeTop sNumG sNumH
  sActLCnt sActRCnt sOvLLen sOvRLen sScLLen sScRLen
  pUEnd pVEnd pInH pNextL pNextR pPosHL pPosHR
  pHeadL pDegHL pScanDegL pActL pActLPos pOvStackL pInOvL pScStackL pInScL
  pHeadR pDegHR pScanDegR pActR pActRPos pOvStackR pInOvR pScStackR pInScR pAdjHL pAdjHR
  aUEnd aVEnd aAlive aInH aPrevL aNextL aPrevR aNextR aFreeStack aPosHL aPosHR aInM aLeftBase
  aHeadL aDegHL aScanDegL aActL aActLPos aMatchL aOvStackL aInOvL aScStackL aInScL aRightBase
  aHeadR aDegHR aScanDegR aActR aActRPos aMatchR aOvStackR aInOvR aScStackR aInScR
  aAdjHL aAdjHR aHK

/-! ### Section 4.8: Lazy-Scan EDCS Maintenance (`addToH`, `removeFromH`, `overfullScan`,
`scanGEdges`, `maintainCode`) -/

private theorem kFlip_mul_deltaGap_ge (P : Params) :
    320 + 2 * P.cOv ≤ P.kFlip * P.deltaGap ∧
      320 + 2 * P.cSc + 160 ≤ P.kFlip * P.deltaGap := by
  have hd : 0 < P.deltaGap := P.deltaGap_pos
  unfold Params.kFlip
  have hlt := Nat.lt_div_mul_add
    (a := max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + P.deltaGap - 1) (b := P.deltaGap) hd
  have hr : ((max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + P.deltaGap - 1) / P.deltaGap + 1) *
      P.deltaGap =
      (max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + P.deltaGap - 1) / P.deltaGap * P.deltaGap +
        P.deltaGap := by ring
  omega

private theorem cSc_mul_gamma_succ_ge (P : Params) :
    P.cScFull + 80 ≤ P.cSc * (P.gamma + 1) := by
  unfold Params.cSc
  have hlt := Nat.lt_div_mul_add (a := P.cScFull + 80 + P.gamma) (b := P.gamma + 1) (by omega)
  have hr : ((P.cScFull + 80 + P.gamma) / (P.gamma + 1) + 1) * (P.gamma + 1) =
      (P.cScFull + 80 + P.gamma) / (P.gamma + 1) * (P.gamma + 1) + (P.gamma + 1) := by ring
  omega

/-- Generic one-side fixed-stride `H`-adjacency invariant (instantiated for Left and Right). -/
private structure AdjSideInv (cap maxE betaScan : ℕ)
    (adjH posH degH scanDeg endSelf inH : ℕ → ℕ) : Prop where
  deg_le : ∀ v < cap, degH v ≤ betaScan
  scan_ge : ∀ v < cap, degH v ≤ scanDeg v
  scan_le : ∀ v < cap, scanDeg v ≤ betaScan
  adj_valid : ∀ v < cap, ∀ p < degH v,
    ∃ h < maxE, adjH (v * betaScan + p) = h + 1 ∧ inH h = 1 ∧ endSelf h = v ∧ posH h = p
  pos_valid : ∀ h < maxE, inH h = 1 →
    endSelf h < cap ∧ posH h < degH (endSelf h) ∧ adjH (endSelf h * betaScan + posH h) = h + 1

private theorem ActInv.of_pos_iff {cap cnt cnt' : ℕ} {a a' p p' d d' : ℕ → ℕ}
    (h : ActInv cap cnt a p d) (hc : cnt' = cnt)
    (ha : ∀ i < cap, a' i = a i) (hp : ∀ u < cap, p' u = p u)
    (hd : ∀ u < cap, (d' u = 0 ↔ d u = 0)) : ActInv cap cnt' a' p' d' where
  cnt_le := hc ▸ h.cnt_le
  act_valid i hi := by
    rw [hc] at hi
    have hv := h.act_valid i hi
    rw [ha i (lt_of_lt_of_le hi h.cnt_le), hp _ hv.1]
    refine ⟨hv.1, hv.2.1, ?_⟩
    have hiff := hd _ hv.1
    have := hv.2.2
    omega
  pos_valid u hu := by
    rw [hp u hu]
    have hiff := hd u hu
    refine ⟨fun h0 => (h.pos_valid u hu).1 (hiff.mp h0), fun hpos => ?_⟩
    obtain ⟨i, hi, h1, h2⟩ := (h.pos_valid u hu).2 (by omega)
    exact ⟨i, hc ▸ hi, h1, (ha i (lt_of_lt_of_le hi h.cnt_le)).trans h2⟩

private theorem ActInv.of_eq {cap cnt cnt' : ℕ} {a a' p p' d d' : ℕ → ℕ}
    (h : ActInv cap cnt a p d) (hc : cnt' = cnt)
    (ha : ∀ i < cap, a' i = a i) (hp : ∀ u < cap, p' u = p u)
    (hd : ∀ u < cap, d' u = d u) : ActInv cap cnt' a' p' d' :=
  h.of_pos_iff hc ha hp fun u hu => by rw [hd u hu]

private theorem AdjSideInv.of_eq {cap maxE bs : ℕ} {aj aj' p p' d d' sc sc' e e' ih ih' : ℕ → ℕ}
    (h : AdjSideInv cap maxE bs aj p d sc e ih)
    (haj : ∀ t < cap * bs, aj' t = aj t) (hp : ∀ k < maxE, p' k = p k)
    (hd : ∀ u < cap, d' u = d u) (hsc : ∀ u < cap, sc' u = sc u)
    (he : ∀ k < maxE, e' k = e k) (hih : ∀ k < maxE, ih' k = ih k) :
    AdjSideInv cap maxE bs aj' p' d' sc' e' ih' where
  deg_le u hu := (hd u hu).symm ▸ h.deg_le u hu
  scan_ge u hu := by
    rw [hd u hu, hsc u hu]
    exact h.scan_ge u hu
  scan_le u hu := (hsc u hu).symm ▸ h.scan_le u hu
  adj_valid u hu q hq := by
    rw [hd u hu] at hq
    obtain ⟨k, hk, h1, h2, h3, h4⟩ := h.adj_valid u hu q hq
    have hlt : u * bs + q < cap * bs := by
      have := h.deg_le u hu
      stride_omega
    exact ⟨k, hk, (haj _ hlt).trans h1, (hih k hk).trans h2, (he k hk).trans h3,
      (hp k hk).trans h4⟩
  pos_valid k hk hkin := by
    rw [hih k hk] at hkin
    obtain ⟨he1, he2, he3⟩ := h.pos_valid k hk hkin
    have hlt : e k * bs + p k < cap * bs := by
      have := h.deg_le _ he1
      stride_omega
    rw [he k hk, hp k hk, hd _ he1, haj _ hlt]
    exact ⟨he1, he2, he3⟩

/-- Add edge handle `rH` to one side's `adjH`, `posH`, `degH`, `act`, and `scanDeg` (`≤ 66` insts).
-/
private def adjHAddSideCode (degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr : ℕ)
    (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal degPtr vReg)
    (.seq (storeArr posPtr rH rVal)
      (.seq (ram[ rVal2 ← vReg * rBetaScan; rVal2 ← rVal2 + rVal; rVal3 ← rH + rOne ])
        (.seq (storeArr adjPtr rVal2 rVal3)
          (.seq (ram[ rVal ← rVal + rOne ])
            (.seq (storeArr degPtr vReg rVal)
              (.seq (.branch (.eq rVal rOne)
                  (actAddCode actPtr actPosPtr actCntSlot vReg)
                  (ram[ rVal ← rVal ]))
                (.seq (loadArr rVal degPtr vReg)
                  (.seq (loadArr rVal2 scanPtr vReg)
                    (.branch (.lt rVal2 rVal)
                      (storeArr scanPtr vReg rVal)
                      (ram[ rVal2 ← rVal2 ]))))))))))

/-- Swap-with-last remove edge handle `rH` from one side's `adjH`, `posH`, `degH`, and `act`
(`≤ 75` insts). -/
private def adjHRemSideCode (degPtr posPtr adjPtr actPtr actPosPtr actCntSlot : ℕ)
    (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal degPtr vReg)
    (.seq (ram[ rVal ← rVal - rOne ])
      (.seq (storeArr degPtr vReg rVal)
        (.seq (loadArr rVal2 posPtr rH)
          (.seq (ram[ rVal3 ← vReg * rBetaScan; rTmp1 ← rVal3 + rVal ])
            (.seq (loadArr rVal4 adjPtr rTmp1)
              (.seq (ram[ rTmp1 ← rVal3 + rVal2 ])
                (.seq (storeArr adjPtr rTmp1 rVal4)
                  (.seq (ram[ rVal4 ← rVal4 - rOne ])
                    (.seq (storeArr posPtr rVal4 rVal2)
                      (.branch (.eq rVal rZero)
                        (actRemCode actPtr actPosPtr actCntSlot vReg)
                        (ram[ rVal ← rVal ])))))))))))

/-- Add alive non-`H` edge `rH` with endpoints `(rU, rV)` to `H` and push `rU, rV` onto
`ovStackL/R` (`≤ 200` insts). -/
def addToHCode : Code .standard 48 :=
  .seq (storeArr pInH rH rOne)
    (.seq (loadHdr rVal sNumH)
      (.seq (ram[ rVal ← rVal + rOne ])
        (.seq (storeHdr sNumH rVal)
          (.seq (adjHAddSideCode pDegHL pPosHL pAdjHL pActL pActLPos sActLCnt pScanDegL rU)
            (.seq (adjHAddSideCode pDegHR pPosHR pAdjHR pActR pActRPos sActRCnt pScanDegR rV)
              (.seq (pushStackCode pInOvL pOvStackL sOvLLen rU)
                (pushStackCode pInOvR pOvStackR sOvRLen rV)))))))

/-- Conditionally push `vReg` onto `scStack` when `scanDeg[vReg] - degH[vReg] > rGamma`. -/
private def maybePushScCode (scanPtr degPtr flagPtr stackPtr lenSlot : ℕ)
    (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal scanPtr vReg)
    (.seq (loadArr rVal2 degPtr vReg)
      (.seq (ram[ rVal ← rVal - rVal2 ])
        (.branch (.lt rGamma rVal)
          (pushStackCode flagPtr stackPtr lenSlot vReg)
          (ram[ rVal ← rVal ]))))

/-- Remove alive `H`-edge `rH` with endpoints `(rU, rV)` from `H` and conditionally push `rU, rV`
onto `scStackL/R` (`≤ 255` insts). -/
def removeFromHCode : Code .standard 48 :=
  .seq (storeArr pInH rH rZero)
    (.seq (loadHdr rVal sNumH)
      (.seq (ram[ rVal ← rVal - rOne ])
        (.seq (storeHdr sNumH rVal)
          (.seq (adjHRemSideCode pDegHL pPosHL pAdjHL pActL pActLPos sActLCnt rU)
            (.seq (adjHRemSideCode pDegHR pPosHR pAdjHR pActR pActRPos sActRCnt rV)
              (.seq (maybePushScCode pScanDegL pDegHL pInScL pScStackL sScLLen rU)
                (maybePushScCode pScanDegR pDegHR pInScR pScStackR sScRLen rV)))))))

private theorem exec_mulAdd_step {w v bs off : ℕ} {vReg offReg dst1 dst2 : Fin 48} {x : Data 48}
    (hv : x.regs vReg = v) (hbs : x.regs rBetaScan = bs) (hoff : x.regs offReg = off)
    (hne : offReg ≠ dst1) (hf1 : Fits w (v * bs)) (hf2 : Fits w (v * bs + off)) :
    ExecWithin w (ram[ dst1 ← vReg * rBetaScan; dst2 ← dst1 + offReg ] : Code .standard 48) x
      ((x.set dst1 (v * bs)).set dst2 (v * bs + off)) 2 := by
  refine WP.execWithin ?_
  wram_exec [hv, hbs, hoff, hne, hf1, hf2]
  rfl

private theorem exec_adjHAddSideCode
    {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr
      cap maxE betaScan v h dB pB adjB aB apB scB : ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rVal3 ∧ vReg ≠ rBase ∧
      vReg ≠ rH ∧ vReg ≠ rZero ∧ vReg ≠ rOne ∧ vReg ≠ rBetaScan)
    {endSelf inH : ℕ → ℕ} {x : Data 48}
    (hb : x.regs rBase = base) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h) (hbs_reg : x.regs rBetaScan = betaScan)
    (hv_lt : v < cap) (hh_lt : h < maxE) (hd_lt : x.mem (dB + v) < betaScan)
    (hend_h : endSelf h = v) (hinH_old : inH h = 0)
    (hptrs : x.mem (base + degPtr) = dB ∧ x.mem (base + posPtr) = pB ∧
      x.mem (base + adjPtr) = adjB ∧ x.mem (base + actPtr) = aB ∧
      x.mem (base + actPosPtr) = apB ∧ x.mem (base + scanPtr) = scB)
    (hdisj_hdr : ∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, scanPtr,
      actCntSlot} : Finset ℕ) →
      (∀ u < cap, base + s ≠ dB + u ∧ base + s ≠ aB + u ∧ base + s ≠ apB + u ∧ base + s ≠ scB + u) ∧
      (∀ k < maxE, base + s ≠ pB + k) ∧
      (∀ t < cap * betaScan, base + s ≠ adjB + t))
    (hcnt_ne_ptrs : ∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, scanPtr} : Finset ℕ) →
      base + actCntSlot ≠ base + s)
    (hdisj_arr :
      (∀ u < cap, ∀ k < maxE,
        dB + u ≠ pB + k ∧ aB + u ≠ pB + k ∧ apB + u ≠ pB + k ∧ scB + u ≠ pB + k) ∧
      (∀ u < cap, ∀ t < cap * betaScan, dB + u ≠ adjB + t ∧ aB + u ≠ adjB + t ∧
        apB + u ≠ adjB + t ∧ scB + u ≠ adjB + t) ∧
      (∀ k < maxE, ∀ t < cap * betaScan, pB + k ≠ adjB + t) ∧
      (∀ u₁ < cap, ∀ u₂ < cap, dB + u₁ ≠ aB + u₂ ∧ dB + u₁ ≠ apB + u₂ ∧ dB + u₁ ≠ scB + u₂ ∧
        aB + u₁ ≠ apB + u₂ ∧ aB + u₁ ≠ scB + u₂ ∧ apB + u₁ ≠ scB + u₂))
    (hadj_old : AdjSideInv cap maxE betaScan (fun t => x.mem (adjB + t)) (fun k => x.mem (pB + k))
      (fun u => x.mem (dB + u)) (fun u => x.mem (scB + u)) endSelf inH)
    (hact_old : ActInv cap (x.mem (base + actCntSlot)) (fun i => x.mem (aB + i))
      (fun u => x.mem (apB + u)) (fun u => x.mem (dB + u)))
    (hfit_s : ∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, scanPtr,
      actCntSlot} : Finset ℕ) →
      Fits w (base + s))
    (hfit_a : Fits w (dB + cap) ∧ Fits w (pB + maxE) ∧ Fits w (adjB + cap * betaScan) ∧
      Fits w (aB + cap) ∧ Fits w (apB + cap) ∧ Fits w (scB + cap) ∧
      Fits w (maxE + 1) ∧ Fits w (betaScan + 1)) :
    ∃ y : Data 48,
      ExecWithin w (adjHAddSideCode degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr vReg)
        x y 68 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      AdjSideInv cap maxE betaScan (fun t => y.mem (adjB + t)) (fun k => y.mem (pB + k))
        (fun u => y.mem (dB + u)) (fun u => y.mem (scB + u)) endSelf (Function.update inH h 1) ∧
      ActInv cap (y.mem (base + actCntSlot)) (fun i => y.mem (aB + i))
        (fun u => y.mem (apB + u)) (fun u => y.mem (dB + u)) ∧
      y.mem (dB + v) = x.mem (dB + v) + 1 ∧
      y.mem (scB + v) = max (x.mem (scB + v)) (x.mem (dB + v) + 1) ∧
      (∀ u < cap, u ≠ v → y.mem (dB + u) = x.mem (dB + u) ∧ y.mem (scB + u) = x.mem (scB + u)) ∧
      (∀ a, a ≠ base + actCntSlot → a ≠ pB + h → a ≠ adjB + (v * betaScan + x.mem (dB + v)) →
        a ≠ dB + v → a ≠ scB + v → (∀ i < cap, a ≠ aB + i) → a ≠ apB + v →
        y.mem a = x.mem a) := by
  obtain ⟨hpd, hpp, hpadj, hpa, hpap, hpsc⟩ := hptrs
  obtain ⟨hf_d, hf_p, hf_adj, hf_a, hf_ap, hf_sc, hf_m1, hf_b1⟩ := hfit_a
  have hslot_lt : v * betaScan + x.mem (dB + v) < cap * betaScan := by stride_omega
  set d := x.mem (dB + v) with hd_def
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 hb hv_reg (hfit_s degPtr (by simp)) (hpd.symm ▸ by fits)
  rw [hpd] at rv1
  have hh1 : x1.regs rH = h := (rr1 rH (by decide) (by decide)).trans hh_reg
  obtain ⟨x2, e2, b2, rr2, mp2, fm2⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := h) (val := d) (idx := rH) (src := rVal)
    (by decide) (by decide) b1 hh1 rv1 (hfit_s posPtr (by simp))
    ((m1 ▸ hpp).symm ▸ by fits)
  rw [m1, hpp] at mp2 fm2
  have hrr2 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → x2.regs i = x.regs i :=
    fun i h1' h2' => (rr2 i h1').trans (rr1 i h1' h2')
  have hv2 : x2.regs vReg = v := (hrr2 vReg hv_ne.1 hv_ne.2.1).trans hv_reg
  have hbs2 : x2.regs rBetaScan = betaScan := (hrr2 rBetaScan (by decide) (by decide)).trans hbs_reg
  have hrv2 : x2.regs rVal = d := (rr2 rVal (by decide)).trans rv1
  have hh2 : x2.regs rH = h := (rr2 rH (by decide)).trans hh1
  have h1_2 : x2.regs rOne = 1 := (hrr2 rOne (by decide) (by decide)).trans h1
  let x3 := ((x2.set rVal2 (v * betaScan)).set rVal2 (v * betaScan + d)).set rVal3 (h + 1)
  have e3 : ExecWithin w
      (ram[ rVal2 ← vReg * rBetaScan; rVal2 ← rVal2 + rVal; rVal3 ← rH + rOne ] : Code .standard 48)
      x2 x3 3 := by
    refine WP.execWithin ?_
    have hf1 : Fits w (v * betaScan) := by fits
    have hf2 : Fits w (v * betaScan + d) := by fits
    have hf3 : Fits w (h + 1) := by fits
    wram_exec [hv2, hbs2, hrv2, hh2, h1_2, hf1, hf2, hf3, hv_ne.2.2.1, hv_ne.2.2.2.1]
    rfl
  have hpadj3 : x3.mem (base + adjPtr) = adjB :=
    (fm2 _ ((hdisj_hdr adjPtr (by simp)).2.1 h hh_lt)).trans hpadj
  obtain ⟨x4, e4, b4, rr4, madj4, fm4⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := adjPtr) (idxVal := v * betaScan + d) (val := h + 1) (idx := rVal2) (src := rVal3)
    (x := x3) (by decide) (by decide) (by wram_simp [x3, b2]) (by wram_simp [x3])
    (by wram_simp [x3]) (hfit_s adjPtr (by simp)) (hpadj3.symm ▸ by fits)
  rw [hpadj3] at madj4 fm4
  have hrv4 : x4.regs rVal = d := (rr4 rVal (by decide)).trans (by wram_simp [x3, hrv2])
  have h1_4 : x4.regs rOne = 1 := (rr4 rOne (by decide)).trans (by wram_simp [x3, h1_2])
  have e5 : ExecWithin w (ram[ rVal ← rVal + rOne ] : Code .standard 48) x4
      (x4.set rVal (d + 1)) 1 :=
    exec_addOne_step hrv4 h1_4 (by fits)
  have hv5 : (x4.set rVal (d + 1)).regs vReg = v := by
    have hne1 := hv_ne.2.1
    have hne2 := hv_ne.2.2.1
    have hne3 := hv_ne.2.2.2.1
    dsimp only [Data.set]
    rw [Function.update_of_ne hne1, rr4 vReg hv_ne.1]
    dsimp only [x3, Data.set]
    update_simp
    exact hv2
  have hpd5 : (x4.set rVal (d + 1)).mem (base + degPtr) = dB :=
    (fm4 _ ((hdisj_hdr degPtr (by simp)).2.2 _ hslot_lt)).trans
      ((fm2 _ ((hdisj_hdr degPtr (by simp)).2.1 h hh_lt)).trans hpd)
  obtain ⟨x6, e6, b6, rr6, md6, fm6⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (val := d + 1) (idx := vReg) (src := rVal)
    (x := x4.set rVal (d + 1)) hv_ne.1 (by decide) (by wram_simp [b4]) hv5 (by wram_simp)
    (hfit_s degPtr (by simp)) (hpd5.symm ▸ by fits)
  rw [hpd5] at md6 fm6
  have hfm6 : ∀ a, a ≠ pB + h → a ≠ adjB + (v * betaScan + d) → a ≠ dB + v → x6.mem a = x.mem a :=
    fun a h1' h2' h3' => (fm6 a h3').trans ((fm4 a h2').trans (fm2 a h1'))
  have hrr6 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → x6.regs i = x.regs i :=
    fun i h1' h2' h3' h4' => by
      rw [rr6 i h1']
      dsimp only [Data.set]
      rw [Function.update_of_ne h2', rr4 i h1']
      dsimp only [x3, Data.set]
      update_simp
      exact hrr2 i h1' h2'
  have hrv6 : x6.regs rVal = d + 1 := (rr6 rVal (by decide)).trans (by wram_simp)
  have h1_6 : x6.regs rOne = 1 :=
    (hrr6 rOne (by decide) (by decide) (by decide) (by decide)).trans h1
  have hv6 : x6.regs vReg = v :=
    (hrr6 vReg hv_ne.1 hv_ne.2.1 hv_ne.2.2.1 hv_ne.2.2.2.1).trans hv_reg
  -- Branch 1: update `act` if `d + 1 = 1` (`d = 0`).
  have hcnt6 : x6.mem (base + actCntSlot) = x.mem (base + actCntSlot) :=
    hfm6 _ ((hdisj_hdr actCntSlot (by simp)).2.1 h hh_lt)
      ((hdisj_hdr actCntSlot (by simp)).2.2 _ hslot_lt)
      ((hdisj_hdr actCntSlot (by simp)).1 v hv_lt).1
  have ha_eq6 : ∀ i < cap, x6.mem (aB + i) = x.mem (aB + i) := fun i hi =>
    hfm6 _ (hdisj_arr.1 i hi h hh_lt).2.1 (hdisj_arr.2.1 i hi _ hslot_lt).2.1
      (hdisj_arr.2.2.2 v hv_lt i hi).1.symm
  have hap_eq6 : ∀ u < cap, x6.mem (apB + u) = x.mem (apB + u) := fun u hu =>
    hfm6 _ (hdisj_arr.1 u hu h hh_lt).2.2.1 (hdisj_arr.2.1 u hu _ hslot_lt).2.2.1
      (hdisj_arr.2.2.2 v hv_lt u hu).2.1.symm
  have hd_other6 : ∀ u < cap, u ≠ v → x6.mem (dB + u) = x.mem (dB + u) := fun u hu hne =>
    hfm6 _ (hdisj_arr.1 u hu h hh_lt).1 (hdisj_arr.2.1 u hu _ hslot_lt).1 (by omega)
  have hact_br : ∃ x7, ExecWithin w
      (.branch (.eq rVal rOne) (actAddCode actPtr actPosPtr actCntSlot vReg) (ram[ rVal ← rVal ]))
      x6 x7 22 ∧ x7.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → x7.regs i = x6.regs i) ∧
      ActInv cap (x7.mem (base + actCntSlot)) (fun i => x7.mem (aB + i))
        (fun u => x7.mem (apB + u)) (fun u => x6.mem (dB + u)) ∧
      (∀ a, a ≠ base + actCntSlot → (∀ i < cap, a ≠ aB + i) → a ≠ apB + v →
        x7.mem a = x6.mem a) := by
    by_cases hd0 : d = 0
    · have hc : (Cond.eq rVal rOne).Holds x6 := by rw [Cond.holds_eq, hrv6, hd0, h1_6]
      have hcnt_lt_cap : x.mem (base + actCntSlot) < cap :=
        hact_old.cnt_lt_of_pos_zero hv_lt ((hact_old.pos_valid v hv_lt).1 hd0)
      have hact_old6 : ActInv cap (x6.mem (base + actCntSlot)) (fun i => x6.mem (aB + i))
          (fun u => x6.mem (apB + u)) (fun u => if u = v then 0 else x6.mem (dB + u)) :=
        hact_old.of_eq hcnt6 ha_eq6 hap_eq6 fun u hu => by
          by_cases huv : u = v
          · subst huv
            simp [← hd_def, hd0]
          · simp only [huv, ↓reduceIte]
            exact hd_other6 u hu huv
      obtain ⟨x7, e7, b7, rr7, hact7, fm7⟩ := exec_actAddCode (w := w) (base := base)
        (actPtr := actPtr) (posPtr := actPosPtr) (cntSlot := actCntSlot) (cap := cap) (v := v)
        (aBase := aB) (pBase := apB) (vReg := vReg)
        ⟨hv_ne.1, hv_ne.2.1, hv_ne.2.2.2.2.1, hv_ne.2.2.2.2.2.2.2.1⟩
        b6 h1_6 hv6 hv_lt
        ((hfm6 _ ((hdisj_hdr actPtr (by simp)).2.1 h hh_lt) ((hdisj_hdr actPtr
          (by simp)).2.2 _ hslot_lt)
          ((hdisj_hdr actPtr (by simp)).1 v hv_lt).1).trans hpa)
        ((hfm6 _ ((hdisj_hdr actPosPtr (by simp)).2.1 h hh_lt) ((hdisj_hdr actPosPtr
          (by simp)).2.2 _ hslot_lt)
          ((hdisj_hdr actPosPtr (by simp)).1 v hv_lt).1).trans hpap)
        (fun a b ha hb => (hdisj_arr.2.2.2 a ha b hb).2.2.2.1)
        (fun a ha => ⟨((hdisj_hdr actCntSlot (by simp)).1 a ha).2.1,
          ((hdisj_hdr actCntSlot (by simp)).1 a ha).2.2.1⟩)
        (fun a ha => ⟨((hdisj_hdr actPtr (by simp)).1 a ha).2.1,
          ((hdisj_hdr actPosPtr (by simp)).1 a ha).2.1,
          ((hdisj_hdr actPtr (by simp)).1 a ha).2.2.1,
          ((hdisj_hdr actPosPtr (by simp)).1 a ha).2.2.1,
          hcnt_ne_ptrs actPtr (by simp), hcnt_ne_ptrs actPosPtr (by simp)⟩)
        hact_old6 (md6 ▸ Nat.succ_pos _)
        ⟨hfit_s actPtr (by simp), hfit_s actPosPtr (by simp), hfit_s actCntSlot (by simp)⟩
        ⟨hf_a, hf_ap⟩
      rw [hcnt6] at fm7
      exact ⟨x7, (e7.branch_pos hc).mono (by omega), b7, rr7, hact7,
        fun a h1' h2' h3' => fm7 a h1' (h2' _ hcnt_lt_cap) h3'⟩
    · have hnc : ¬(Cond.eq rVal rOne).Holds x6 := by
        rw [Cond.holds_eq, hrv6, h1_6]
        omega
      have e7 := exec_nop_step (w := w) rVal x6
      have hact7 : ActInv cap (x6.mem (base + actCntSlot)) (fun i => x6.mem (aB + i))
          (fun u => x6.mem (apB + u)) (fun u => x6.mem (dB + u)) :=
        hact_old.of_pos_iff hcnt6 ha_eq6 hap_eq6 fun u hu => by
          by_cases huv : u = v
          · subst huv
            rw [md6]
            omega
          · rw [hd_other6 u hu huv]
      exact ⟨x6, (e7.branch_neg hnc).mono (by omega), b6, fun _ _ _ => rfl, hact7,
        fun _ _ _ _ => rfl⟩
  obtain ⟨x7, e7, b7, rr7, hact7, fm7⟩ := hact_br
  have hfm7 : ∀ a, a ≠ base + actCntSlot → a ≠ pB + h → a ≠ adjB + (v * betaScan + d) →
      a ≠ dB + v → (∀ i < cap, a ≠ aB + i) → a ≠ apB + v → x7.mem a = x.mem a :=
    fun a h1' h2' h3' h4' h5' h6' => (fm7 a h1' h5' h6').trans (hfm6 a h2' h3' h4')
  -- Update `scanDeg[v] := max(scanDeg[v], d + 1)`.
  have hpd7 : x7.mem (base + degPtr) = dB :=
    (hfm7 _ (hcnt_ne_ptrs degPtr (by simp)).symm ((hdisj_hdr degPtr (by simp)).2.1 h hh_lt)
      ((hdisj_hdr degPtr (by simp)).2.2 _ hslot_lt) ((hdisj_hdr degPtr (by simp)).1 v hv_lt).1
      (fun i hi => ((hdisj_hdr degPtr (by simp)).1 i hi).2.1)
      ((hdisj_hdr degPtr (by simp)).1 v hv_lt).2.2.1).trans hpd
  have hpsc7 : x7.mem (base + scanPtr) = scB :=
    (hfm7 _ (hcnt_ne_ptrs scanPtr (by simp)).symm ((hdisj_hdr scanPtr (by simp)).2.1 h hh_lt)
      ((hdisj_hdr scanPtr (by simp)).2.2 _ hslot_lt) ((hdisj_hdr scanPtr (by simp)).1 v hv_lt).1
      (fun i hi => ((hdisj_hdr scanPtr (by simp)).1 i hi).2.1)
      ((hdisj_hdr scanPtr (by simp)).1 v hv_lt).2.2.1).trans hpsc
  have hv7 : x7.regs vReg = v := (rr7 vReg hv_ne.1 hv_ne.2.1).trans hv6
  have hdv7 : x7.mem (dB + v) = d + 1 :=
    (fm7 _ ((hdisj_hdr actCntSlot (by simp)).1 v hv_lt).1.symm
      (fun i hi => (hdisj_arr.2.2.2 v hv_lt i hi).1)
      (hdisj_arr.2.2.2 v hv_lt v hv_lt).2.1).trans md6
  have hscv7 : x7.mem (scB + v) = x.mem (scB + v) :=
    hfm7 _ ((hdisj_hdr actCntSlot (by simp)).1 v hv_lt).2.2.2.symm
      (hdisj_arr.1 v hv_lt h hh_lt).2.2.2 (hdisj_arr.2.1 v hv_lt _ hslot_lt).2.2.2
      (hdisj_arr.2.2.2 v hv_lt v hv_lt).2.2.1.symm
      (fun i hi => (hdisj_arr.2.2.2 i hi v hv_lt).2.2.2.2.1.symm)
      (hdisj_arr.2.2.2 v hv_lt v hv_lt).2.2.2.2.2.symm
  obtain ⟨x8, e8, m8, b8, rv8, rr8⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 b7 hv7 (hfit_s degPtr (by simp)) (hpd7.symm ▸ by fits)
  rw [hpd7, hdv7] at rv8
  have hv8 : x8.regs vReg = v := (rr8 vReg hv_ne.1 hv_ne.2.1).trans hv7
  obtain ⟨x9, e9, m9, b9, rv9, rr9⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := scanPtr) (idxVal := v) (dst := rVal2) (idx := vReg)
    (by decide) hv_ne.1 b8 hv8 (hfit_s scanPtr (by simp)) ((m8 ▸ hpsc7).symm ▸ by fits)
  rw [m8, hpsc7, hscv7] at rv9
  have hrv9 : x9.regs rVal = d + 1 := (rr9 rVal (by decide) (by decide)).trans rv8
  have hv9 : x9.regs vReg = v := (rr9 vReg hv_ne.1 hv_ne.2.2.1).trans hv8
  have hsc_br : ∃ y, ExecWithin w
      (.branch (.lt rVal2 rVal) (storeArr scanPtr vReg rVal) (ram[ rVal2 ← rVal2 ])) x9 y 7 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal2 → y.regs i = x9.regs i) ∧
      y.mem (scB + v) = max (x.mem (scB + v)) (d + 1) ∧
      (∀ a, a ≠ scB + v → y.mem a = x7.mem a) := by
    by_cases hlt : x.mem (scB + v) < d + 1
    · have hc : (Cond.lt rVal2 rVal).Holds x9 := by
        rw [Cond.holds_lt, rv9, hrv9]
        exact hlt
      obtain ⟨y, e10, by_, rry, msc, fmy⟩ := exec_storeArr_step (w := w) (base := base)
        (ptrSlot := scanPtr) (idxVal := v) (val := d + 1) (idx := vReg) (src := rVal)
        hv_ne.1 (by decide) b9 hv9 hrv9 (hfit_s scanPtr (by simp))
        ((m9 ▸ m8 ▸ hpsc7).symm ▸ by fits)
      rw [m9, m8, hpsc7] at msc fmy
      exact ⟨y, (e10.branch_pos hc).mono (by omega), by_, fun i hi _ => rry i hi,
        msc.trans (Nat.max_eq_right (le_of_lt hlt)).symm, fmy⟩
    · have hnc : ¬(Cond.lt rVal2 rVal).Holds x9 := by
        rw [Cond.holds_lt, rv9, hrv9]
        exact hlt
      have e10 := exec_nop_step (w := w) rVal2 x9
      exact ⟨x9, (e10.branch_neg hnc).mono (by omega), b9, fun _ _ _ => rfl,
        by rw [m9, m8, hscv7, Nat.max_eq_left (by omega)], fun a _ => by rw [m9, m8]⟩
  obtain ⟨y, e10, by_, rry, hscv_y, fmy⟩ := hsc_br
  have he_exec : ExecWithin w
      (adjHAddSideCode degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr vReg) x y 68 :=
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq e10))))))))).mono
      (by omega)
  clear e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have hframe_all : ∀ a, a ≠ base + actCntSlot → a ≠ pB + h → a ≠ adjB + (v * betaScan + d) →
      a ≠ dB + v → a ≠ scB + v → (∀ i < cap, a ≠ aB + i) → a ≠ apB + v → y.mem a = x.mem a :=
    fun a h1' h2' h3' h4' h5' h6' h7' => (fmy a h5').trans (hfm7 a h1' h2' h3' h4' h6' h7')
  have hdv_y : y.mem (dB + v) = d + 1 :=
    (fmy _ (hdisj_arr.2.2.2 v hv_lt v hv_lt).2.2.1).trans hdv7
  have hd_other : ∀ u < cap, u ≠ v → y.mem (dB + u) = x.mem (dB + u) := fun u hu hne =>
    hframe_all _ ((hdisj_hdr actCntSlot (by simp)).1 u hu).1.symm
      (hdisj_arr.1 u hu h hh_lt).1 (hdisj_arr.2.1 u hu _ hslot_lt).1 (by omega)
      (hdisj_arr.2.2.2 u hu v hv_lt).2.2.1 (fun i hi => (hdisj_arr.2.2.2 u hu i hi).1)
      (hdisj_arr.2.2.2 u hu v hv_lt).2.1
  have hsc_other : ∀ u < cap, u ≠ v → y.mem (scB + u) = x.mem (scB + u) := fun u hu hne =>
    hframe_all _ ((hdisj_hdr actCntSlot (by simp)).1 u hu).2.2.2.symm
      (hdisj_arr.1 u hu h hh_lt).2.2.2 (hdisj_arr.2.1 u hu _ hslot_lt).2.2.2
      (hdisj_arr.2.2.2 v hv_lt u hu).2.2.1.symm (by omega)
      (fun i hi => (hdisj_arr.2.2.2 i hi u hu).2.2.2.2.1.symm)
      (hdisj_arr.2.2.2 v hv_lt u hu).2.2.2.2.2.symm
  have hpos_h_y : y.mem (pB + h) = d :=
    (fmy _ (hdisj_arr.1 v hv_lt h hh_lt).2.2.2.symm).trans
      ((fm7 _ ((hdisj_hdr actCntSlot (by simp)).2.1 h hh_lt).symm
        (fun i hi => (hdisj_arr.1 i hi h hh_lt).2.1.symm)
        (hdisj_arr.1 v hv_lt h hh_lt).2.2.1.symm).trans
      ((fm6 _ (hdisj_arr.1 v hv_lt h hh_lt).1.symm).trans
        ((fm4 _ (hdisj_arr.2.2.1 h hh_lt _ hslot_lt)).trans mp2)))
  have hadj_new_y : y.mem (adjB + (v * betaScan + d)) = h + 1 :=
    (fmy _ (hdisj_arr.2.1 v hv_lt _ hslot_lt).2.2.2.symm).trans
      ((fm7 _ ((hdisj_hdr actCntSlot (by simp)).2.2 _ hslot_lt).symm
        (fun i hi => (hdisj_arr.2.1 i hi _ hslot_lt).2.1.symm)
        (hdisj_arr.2.1 v hv_lt _ hslot_lt).2.2.1.symm).trans
      ((fm6 _ (hdisj_arr.2.1 v hv_lt _ hslot_lt).1.symm).trans madj4))
  have hadj_y : AdjSideInv cap maxE betaScan (fun t => y.mem (adjB + t)) (fun k => y.mem (pB + k))
      (fun u => y.mem (dB + u)) (fun u => y.mem (scB + u)) endSelf (Function.update inH h 1) := by
    have hadj_other : ∀ t < cap * betaScan, t ≠ v * betaScan + d →
        y.mem (adjB + t) = x.mem (adjB + t) := fun t ht hne =>
      hframe_all _ ((hdisj_hdr actCntSlot (by simp)).2.2 t ht).symm
        (hdisj_arr.2.2.1 h hh_lt t ht).symm (fun heq => hne (Nat.add_left_cancel heq))
        (hdisj_arr.2.1 v hv_lt t ht).1.symm (hdisj_arr.2.1 v hv_lt t ht).2.2.2.symm
        (fun i hi => (hdisj_arr.2.1 i hi t ht).2.1.symm)
        (hdisj_arr.2.1 v hv_lt t ht).2.2.1.symm
    have hpos_other : ∀ k < maxE, k ≠ h → y.mem (pB + k) = x.mem (pB + k) := fun k hk hne =>
      hframe_all _ ((hdisj_hdr actCntSlot (by simp)).2.1 k hk).symm
        (fun heq => hne (Nat.add_left_cancel heq))
        (hdisj_arr.2.2.1 k hk _ hslot_lt) (hdisj_arr.1 v hv_lt k hk).1.symm
        (hdisj_arr.1 v hv_lt k hk).2.2.2.symm
        (fun i hi => (hdisj_arr.1 i hi k hk).2.1.symm)
        (hdisj_arr.1 v hv_lt k hk).2.2.1.symm
    have hdeg_le_y : ∀ u < cap, y.mem (dB + u) ≤ betaScan := fun u hu => by
      by_cases huv : u = v
      · subst huv
        rw [hdv_y]
        exact Nat.succ_le_of_lt hd_lt
      · rw [hd_other u hu huv]
        exact hadj_old.deg_le u hu
    exact {
      deg_le := hdeg_le_y
      scan_ge := fun u hu => by
        by_cases huv : u = v
        · subst huv
          rw [hdv_y, hscv_y]
          exact le_max_right _ _
        · rw [hd_other u hu huv, hsc_other u hu huv]
          exact hadj_old.scan_ge u hu
      scan_le := fun u hu => by
        by_cases huv : u = v
        · subst huv
          rw [hscv_y]
          exact max_le (hadj_old.scan_le u hu) (Nat.succ_le_of_lt hd_lt)
        · rw [hsc_other u hu huv]
          exact hadj_old.scan_le u hu
      adj_valid := fun u hu p hp => by
        have hdu_le := hdeg_le_y u hu
        have hup_lt : u * betaScan + p < cap * betaScan := by stride_omega
        by_cases hcase : u = v ∧ p = d
        · rcases hcase with ⟨rfl, rfl⟩
          exact ⟨h, hh_lt, hadj_new_y, by simp, hend_h, hpos_h_y⟩
        · have hp_old : p < x.mem (dB + u) := by
            by_cases huv : u = v
            · subst huv
              rw [hdv_y] at hp
              exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) (fun heq => hcase ⟨rfl, heq⟩)
            · rwa [hd_other u hu huv] at hp
          obtain ⟨k, hk_lt, hadj_k, hin_k, hend_k, hpos_k⟩ := hadj_old.adj_valid u hu p hp_old
          have hk_ne : k ≠ h := fun heq => by
            subst heq
            rw [hinH_old] at hin_k
            exact absurd hin_k (by decide)
          have hidx_ne : u * betaScan + p ≠ v * betaScan + d := fun heq =>
            hcase (Nat.mul_add_inj_right (lt_of_lt_of_le hp_old (hadj_old.deg_le u hu)) hd_lt heq)
          exact ⟨k, hk_lt, (hadj_other _ hup_lt hidx_ne).trans hadj_k, by simp [hk_ne, hin_k],
            hend_k, (hpos_other k hk_lt hk_ne).trans hpos_k⟩
      pos_valid := fun k hk_lt hin_k => by
        by_cases hkh : k = h
        · subst hkh
          rw [hend_h, hpos_h_y, hdv_y, hadj_new_y]
          exact ⟨hv_lt, Nat.lt_succ_self d, rfl⟩
        · simp only [Function.update_of_ne hkh] at hin_k
          obtain ⟨he_lt, hp_lt, hadj_k⟩ := hadj_old.pos_valid k hk_lt hin_k
          have hdeg_e := hadj_old.deg_le _ he_lt
          have hidx_lt : endSelf k * betaScan + x.mem (pB + k) < cap * betaScan := by stride_omega
          have hidx_ne : endSelf k * betaScan + x.mem (pB + k) ≠ v * betaScan + d := fun heq => by
            have ⟨hev, hpeq⟩ := Nat.mul_add_inj_right (lt_of_lt_of_le hp_lt hdeg_e) hd_lt heq
            rw [hev, hpeq] at hp_lt
            exact Nat.lt_irrefl d hp_lt
          rw [hpos_other k hk_lt hkh, hadj_other _ hidx_lt hidx_ne]
          refine ⟨he_lt, ?_, hadj_k⟩
          by_cases hev : endSelf k = v
          · rw [hev, hdv_y]
            rw [hev] at hp_lt
            exact Nat.lt_succ_of_lt hp_lt
          · rw [hd_other _ he_lt hev]
            exact hp_lt
    }
  have hact_y : ActInv cap (y.mem (base + actCntSlot)) (fun i => y.mem (aB + i))
      (fun u => y.mem (apB + u)) (fun u => y.mem (dB + u)) :=
    hact7.of_eq (fmy _ ((hdisj_hdr actCntSlot (by simp)).1 v hv_lt).2.2.2)
      (fun i hi => fmy _ (hdisj_arr.2.2.2 i hi v hv_lt).2.2.2.2.1)
      (fun u hu => fmy _ (hdisj_arr.2.2.2 u hu v hv_lt).2.2.2.2.2)
      (fun u hu => (fmy _ (hdisj_arr.2.2.2 u hu v hv_lt).2.2.1).trans
        (fm7 _ ((hdisj_hdr actCntSlot (by simp)).1 u hu).1.symm
          (fun i hi => (hdisj_arr.2.2.2 u hu i hi).1) (hdisj_arr.2.2.2 u hu v hv_lt).2.1))
  refine ⟨y, he_exec, by_, fun i hi1 hi2 hi3 hi4 =>
      (rry i hi1 hi3).trans ((rr9 i hi1 hi3).trans ((rr8 i hi1 hi2).trans
        ((rr7 i hi1 hi2).trans (hrr6 i hi1 hi2 hi3 hi4)))),
    hadj_y, hact_y, hdv_y, hscv_y, fun u hu hne => ⟨hd_other u hu hne, hsc_other u hu hne⟩,
    hframe_all⟩

private theorem exec_adjHRemSideCode
    {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
      cap maxE betaScan v h dB pB adjB aB apB scB : ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rVal3 ∧ vReg ≠ rVal4 ∧
      vReg ≠ rTmp1 ∧ vReg ≠ rBase ∧ vReg ≠ rH ∧ vReg ≠ rZero ∧ vReg ≠ rOne ∧ vReg ≠ rBetaScan)
    {endSelf inH : ℕ → ℕ} {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h) (hbs_reg : x.regs rBetaScan = betaScan)
    (hv_lt : v < cap) (hh_lt : h < maxE)
    (hend_h : endSelf h = v) (hinH_old : inH h = 1)
    (hptrs : x.mem (base + degPtr) = dB ∧ x.mem (base + posPtr) = pB ∧
      x.mem (base + adjPtr) = adjB ∧ x.mem (base + actPtr) = aB ∧
      x.mem (base + actPosPtr) = apB)
    (hdisj_hdr : ∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, actCntSlot} : Finset ℕ) →
      (∀ u < cap, base + s ≠ dB + u ∧ base + s ≠ aB + u ∧ base + s ≠ apB + u ∧ base + s ≠ scB + u) ∧
      (∀ k < maxE, base + s ≠ pB + k) ∧
      (∀ t < cap * betaScan, base + s ≠ adjB + t))
    (hcnt_ne_ptrs : ∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr} : Finset ℕ) →
      base + actCntSlot ≠ base + s)
    (hdisj_arr :
      (∀ u < cap, ∀ k < maxE,
        dB + u ≠ pB + k ∧ aB + u ≠ pB + k ∧ apB + u ≠ pB + k ∧ scB + u ≠ pB + k) ∧
      (∀ u < cap, ∀ t < cap * betaScan, dB + u ≠ adjB + t ∧ aB + u ≠ adjB + t ∧
        apB + u ≠ adjB + t ∧ scB + u ≠ adjB + t) ∧
      (∀ k < maxE, ∀ t < cap * betaScan, pB + k ≠ adjB + t) ∧
      (∀ u₁ < cap, ∀ u₂ < cap, dB + u₁ ≠ aB + u₂ ∧ dB + u₁ ≠ apB + u₂ ∧ dB + u₁ ≠ scB + u₂ ∧
        aB + u₁ ≠ apB + u₂ ∧ aB + u₁ ≠ scB + u₂ ∧ apB + u₁ ≠ scB + u₂))
    (hadj_old : AdjSideInv cap maxE betaScan (fun t => x.mem (adjB + t)) (fun k => x.mem (pB + k))
      (fun u => x.mem (dB + u)) (fun u => x.mem (scB + u)) endSelf inH)
    (hact_old : ActInv cap (x.mem (base + actCntSlot)) (fun i => x.mem (aB + i))
      (fun u => x.mem (apB + u)) (fun u => x.mem (dB + u)))
    (hfit_s : ∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, actCntSlot} : Finset ℕ) →
      Fits w (base + s))
    (hfit_a : Fits w (dB + cap) ∧ Fits w (pB + maxE) ∧ Fits w (adjB + cap * betaScan) ∧
      Fits w (aB + cap) ∧ Fits w (apB + cap) ∧ Fits w (maxE + 1) ∧ Fits w (betaScan + 1)) :
    ∃ y : Data 48,
      ExecWithin w (adjHRemSideCode degPtr posPtr adjPtr actPtr actPosPtr actCntSlot vReg) x y 78 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 → i ≠ rTmp1 →
        y.regs i = x.regs i) ∧
      AdjSideInv cap maxE betaScan (fun t => y.mem (adjB + t)) (fun k => y.mem (pB + k))
        (fun u => y.mem (dB + u)) (fun u => y.mem (scB + u)) endSelf (Function.update inH h 0) ∧
      ActInv cap (y.mem (base + actCntSlot)) (fun i => y.mem (aB + i))
        (fun u => y.mem (apB + u)) (fun u => y.mem (dB + u)) ∧
      1 ≤ x.mem (dB + v) ∧
      y.mem (dB + v) = x.mem (dB + v) - 1 ∧
      (∀ u < cap, u ≠ v → y.mem (dB + u) = x.mem (dB + u)) ∧
      (∀ q < x.mem (pB + h),
        y.mem (adjB + (v * betaScan + q)) = x.mem (adjB + (v * betaScan + q))) ∧
      (∀ a, a ≠ base + actCntSlot → a ≠ dB + v →
        (∀ k < maxE, a ≠ pB + k) → (∀ t < cap * betaScan, a ≠ adjB + t) →
        (∀ i < cap, a ≠ aB + i) → (∀ u < cap, a ≠ apB + u) → y.mem a = x.mem a) := by
  obtain ⟨hpd, hpp, hpadj, hpa, hpap⟩ := hptrs
  obtain ⟨hf_d, hf_p, hf_adj, hf_a, hf_ap, hf_m1, hf_b1⟩ := hfit_a
  have hpos_h := hadj_old.pos_valid h hh_lt hinH_old
  rw [hend_h] at hpos_h
  set d := x.mem (dB + v) with hd_def
  set p := x.mem (pB + h) with hp_def
  have hd_pos : 1 ≤ d := by omega
  have hd_le_b : d ≤ betaScan := hadj_old.deg_le v hv_lt
  set d' := d - 1 with hd'_def
  have hlast_slot_lt : v * betaScan + d' < cap * betaScan := by stride_omega
  have hp_slot_lt : v * betaScan + p < cap * betaScan := by stride_omega
  obtain ⟨hLast, hhLast_lt, hadj_last, hin_last, hend_last, hpos_last⟩ :=
    hadj_old.adj_valid v hv_lt d' (by omega)
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 hb hv_reg (hfit_s degPtr (by simp)) (hpd.symm ▸ by fits)
  rw [hpd] at rv1
  have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide)).trans h1
  have e2 : ExecWithin w (ram[ rVal ← rVal - rOne ] : Code .standard 48) x1
      (x1.set rVal d') 1 := exec_subOne_step rv1 h1_1 (by fits)
  have hv2 : (x1.set rVal d').regs vReg = v := by
    dsimp only [Data.set]
    rw [Function.update_of_ne hv_ne.2.1]
    exact (rr1 vReg hv_ne.1 hv_ne.2.1).trans hv_reg
  obtain ⟨x3, e3, b3, rr3, md3, fm3⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (val := d') (idx := vReg) (src := rVal)
    (x := x1.set rVal d') hv_ne.1 (by decide) (by wram_simp [b1]) hv2 (by wram_simp)
    (hfit_s degPtr (by simp)) ((m1 ▸ hpd).symm ▸ by fits)
  rw [Data.set_mem, m1, hpd] at md3 fm3
  have hrr3 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → x3.regs i = x.regs i := fun i h1' h2' => by
    rw [rr3 i h1']
    dsimp only [Data.set]
    rw [Function.update_of_ne h2']
    exact rr1 i h1' h2'
  have hh3 : x3.regs rH = h := (hrr3 rH (by decide) (by decide)).trans hh_reg
  have hpp3 : x3.mem (base + posPtr) = pB :=
    (fm3 _ ((hdisj_hdr posPtr (by simp)).1 v hv_lt).1).trans hpp
  obtain ⟨x4, e4, m4, b4, rv4, rr4⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := h) (dst := rVal2) (idx := rH)
    (by decide) (by decide) b3 hh3 (hfit_s posPtr (by simp)) (hpp3.symm ▸ by fits)
  rw [hpp3, fm3 _ (hdisj_arr.1 v hv_lt h hh_lt).1.symm] at rv4
  have hv4 : x4.regs vReg = v := (rr4 vReg hv_ne.1 hv_ne.2.2.1).trans ((rr3 vReg hv_ne.1).trans hv2)
  have hbs4 : x4.regs rBetaScan = betaScan :=
    (rr4 rBetaScan (by decide) (by decide)).trans
      ((hrr3 rBetaScan (by decide) (by decide)).trans hbs_reg)
  have hrv4 : x4.regs rVal = d' :=
    (rr4 rVal (by decide) (by decide)).trans ((rr3 rVal (by decide)).trans (by wram_simp))
  let x5 := (x4.set rVal3 (v * betaScan)).set rTmp1 (v * betaScan + d')
  have e5 : ExecWithin w (ram[ rVal3 ← vReg * rBetaScan; rTmp1 ← rVal3 + rVal ] : Code .standard 48)
      x4 x5 2 := exec_mulAdd_step hv4 hbs4 hrv4 (by decide) (by fits) (by fits)
  have hpadj5 : x5.mem (base + adjPtr) = adjB :=
    (congrFun m4 _).trans ((fm3 _ ((hdisj_hdr adjPtr (by simp)).1 v hv_lt).1).trans hpadj)
  obtain ⟨x6, e6, m6, b6, rv6, rr6⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := adjPtr) (idxVal := v * betaScan + d') (dst := rVal4) (idx := rTmp1)
    (x := x5) (by decide) (by decide) (by wram_simp [x5, b4]) (by wram_simp [x5])
    (hfit_s adjPtr (by simp)) (hpadj5.symm ▸ by fits)
  rw [hpadj5] at rv6
  have hlast_eq6 : x5.mem (adjB + (v * betaScan + d')) = hLast + 1 :=
    (congrFun m4 _).trans ((fm3 _ (hdisj_arr.2.1 v hv_lt _ hlast_slot_lt).1.symm).trans hadj_last)
  rw [hlast_eq6] at rv6
  have hrv3_6 : x6.regs rVal3 = v * betaScan :=
    (rr6 rVal3 (by decide) (by decide)).trans (by wram_simp [x5])
  have hrv2_6 : x6.regs rVal2 = p :=
    (rr6 rVal2 (by decide) (by decide)).trans (by wram_simp [x5, rv4, hp_def])
  have e7 : ExecWithin w (ram[ rTmp1 ← rVal3 + rVal2 ] : Code .standard 48) x6
      (x6.set rTmp1 (v * betaScan + p)) 1 := by
    refine WP.execWithin ?_
    have hf : Fits w (v * betaScan + p) := by fits
    wram_exec [hrv3_6, hrv2_6, hf]
    rfl
  have hpadj7 : (x6.set rTmp1 (v * betaScan + p)).mem (base + adjPtr) = adjB :=
    (congrFun m6 _).trans hpadj5
  obtain ⟨x8, e8, b8, rr8, madj8, fm8⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := adjPtr) (idxVal := v * betaScan + p) (val := hLast + 1) (idx := rTmp1) (src :=
      rVal4)
    (x := x6.set rTmp1 (v * betaScan + p)) (by decide) (by decide) (by wram_simp [b6])
    (by wram_simp) (by wram_simp [rv6]) (hfit_s adjPtr (by simp)) (hpadj7.symm ▸ by fits)
  rw [hpadj7] at madj8 fm8
  have hrr8 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 → i ≠ rTmp1 →
      x8.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' => by
    rw [rr8 i h1']
    dsimp only [Data.set]
    rw [Function.update_of_ne h6', rr6 i h1' h5']
    dsimp only [x5, Data.set]
    rw [Function.update_of_ne h6', Function.update_of_ne h4', rr4 i h1' h3']
    exact hrr3 i h1' h2'
  have hrv4_8 : x8.regs rVal4 = hLast + 1 := (rr8 rVal4 (by decide)).trans (by wram_simp [rv6])
  have h1_8 : x8.regs rOne = 1 :=
    (hrr8 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
  have e9 : ExecWithin w (ram[ rVal4 ← rVal4 - rOne ] : Code .standard 48) x8
      (x8.set rVal4 hLast) 1 :=
    exec_subOne_step hrv4_8 h1_8 (by fits)
  have hrv2_9 : (x8.set rVal4 hLast).regs rVal2 = p := by
    dsimp only [Data.set]
    rw [Function.update_of_ne (by decide), rr8 rVal2 (by decide)]
    dsimp only [Data.set]
    rw [Function.update_of_ne (by decide)]
    exact hrv2_6
  have hpp9 : (x8.set rVal4 hLast).mem (base + posPtr) = pB :=
    (fm8 _ ((hdisj_hdr posPtr (by simp)).2.2 _ hp_slot_lt)).trans
      ((congrFun m6 _).trans ((congrFun m4 _).trans hpp3))
  obtain ⟨x10, e10, b10, rr10, mp10, fm10⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := hLast) (val := p) (idx := rVal4) (src := rVal2)
    (x := x8.set rVal4 hLast) (by decide) (by decide) (by wram_simp [b8]) (by wram_simp) hrv2_9
    (hfit_s posPtr (by simp)) (hpp9.symm ▸ by fits)
  rw [hpp9] at mp10 fm10
  have hfm10 : ∀ a, a ≠ dB + v → a ≠ adjB + (v * betaScan + p) → a ≠ pB + hLast →
      x10.mem a = x.mem a := fun a h1' h2' h3' =>
    (fm10 a h3').trans ((fm8 a h2').trans ((congrFun m6 a).trans ((congrFun m4 a).trans
      (fm3 a h1'))))
  have hrr10 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 → i ≠ rTmp1 →
      x10.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' => by
    rw [rr10 i h1']
    dsimp only [Data.set]
    rw [Function.update_of_ne h5']
    exact hrr8 i h1' h2' h3' h4' h5' h6'
  have hrv10 : x10.regs rVal = d' := by
    rw [rr10 rVal (by decide)]
    dsimp only [Data.set]
    rw [Function.update_of_ne (by decide), rr8 rVal (by decide)]
    dsimp only [Data.set]
    rw [Function.update_of_ne (by decide), rr6 rVal (by decide) (by decide)]
    dsimp only [x5, Data.set]
    update_simp
    exact hrv4
  have h0_10 : x10.regs rZero = 0 :=
    (hrr10 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0
  have h1_10 : x10.regs rOne = 1 :=
    (hrr10 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
  have hv10 : x10.regs vReg = v :=
    (hrr10 vReg hv_ne.1 hv_ne.2.1 hv_ne.2.2.1 hv_ne.2.2.2.1 hv_ne.2.2.2.2.1 hv_ne.2.2.2.2.2.1).trans
      hv_reg
  have hdv10 : x10.mem (dB + v) = d' :=
    (fm10 _ (hdisj_arr.1 v hv_lt hLast hhLast_lt).1).trans
      ((fm8 _ (hdisj_arr.2.1 v hv_lt _ hp_slot_lt).1).trans
        ((congrFun m6 _).trans ((congrFun m4 _).trans md3)))
  -- Branch: if `d' = 0`, remove `v` from `act`.
  have hact_br : ∃ y, ExecWithin w
      (.branch (.eq rVal rZero) (actRemCode actPtr actPosPtr actCntSlot vReg) (ram[ rVal ← rVal ]))
      x10 y 38 ∧ y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x10.regs i) ∧
      ActInv cap (y.mem (base + actCntSlot)) (fun i => y.mem (aB + i))
        (fun u => y.mem (apB + u)) (fun u => x10.mem (dB + u)) ∧
      (∀ a, a ≠ base + actCntSlot → (∀ i < cap, a ≠ aB + i) → (∀ u < cap, a ≠ apB + u) →
        y.mem a = x10.mem a) := by
    have hcnt10 : x10.mem (base + actCntSlot) = x.mem (base + actCntSlot) :=
      hfm10 _ ((hdisj_hdr actCntSlot (by simp)).1 v hv_lt).1
        ((hdisj_hdr actCntSlot (by simp)).2.2 _ hp_slot_lt)
        ((hdisj_hdr actCntSlot (by simp)).2.1 hLast hhLast_lt)
    have ha_eq : ∀ i < cap, x10.mem (aB + i) = x.mem (aB + i) := fun i hi =>
      hfm10 _ (hdisj_arr.2.2.2 v hv_lt i hi).1.symm (hdisj_arr.2.1 i hi _ hp_slot_lt).2.1
        (hdisj_arr.1 i hi hLast hhLast_lt).2.1
    have hap_eq : ∀ u < cap, x10.mem (apB + u) = x.mem (apB + u) := fun u hu =>
      hfm10 _ (hdisj_arr.2.2.2 v hv_lt u hu).2.1.symm (hdisj_arr.2.1 u hu _ hp_slot_lt).2.2.1
        (hdisj_arr.1 u hu hLast hhLast_lt).2.2.1
    have hd_other10 : ∀ u < cap, u ≠ v → x10.mem (dB + u) = x.mem (dB + u) := fun u hu hne =>
      hfm10 _ (by omega) (hdisj_arr.2.1 u hu _ hp_slot_lt).1 (hdisj_arr.1 u hu hLast hhLast_lt).1
    by_cases hd'0 : d' = 0
    · have hc : (Cond.eq rVal rZero).Holds x10 := by rw [Cond.holds_eq, hrv10, hd'0, h0_10]
      have hd_eq1 : d = 1 := by omega
      have hact_old10 : ActInv cap (x10.mem (base + actCntSlot)) (fun i => x10.mem (aB + i))
          (fun u => x10.mem (apB + u)) (fun u => if u = v then 1 else x10.mem (dB + u)) :=
        hact_old.of_eq hcnt10 ha_eq hap_eq fun u hu => by
          by_cases huv : u = v
          · subst huv
            simp [← hd_def, hd_eq1]
          · simp only [huv, ↓reduceIte]
            exact hd_other10 u hu huv
      obtain ⟨y, e11, by_, rry, hact_y, fmy⟩ := exec_actRemCode (w := w) (base := base)
        (actPtr := actPtr) (posPtr := actPosPtr) (cntSlot := actCntSlot) (cap := cap) (v := v)
        (aBase := aB) (pBase := apB) (vReg := vReg)
        ⟨hv_ne.1, hv_ne.2.1, hv_ne.2.2.1, hv_ne.2.2.2.1, hv_ne.2.2.2.2.2.2.1,
          hv_ne.2.2.2.2.2.2.2.2.1, hv_ne.2.2.2.2.2.2.2.2.2.1⟩
        b10 h0_10 h1_10 hv10 hv_lt
        ((hfm10 _ ((hdisj_hdr actPtr (by simp)).1 v hv_lt).1
          ((hdisj_hdr actPtr (by simp)).2.2 _ hp_slot_lt)
          ((hdisj_hdr actPtr (by simp)).2.1 hLast hhLast_lt)).trans hpa)
        ((hfm10 _ ((hdisj_hdr actPosPtr (by simp)).1 v hv_lt).1
          ((hdisj_hdr actPosPtr (by simp)).2.2 _ hp_slot_lt)
          ((hdisj_hdr actPosPtr (by simp)).2.1 hLast hhLast_lt)).trans hpap)
        (fun a b ha hb => (hdisj_arr.2.2.2 a ha b hb).2.2.2.1)
        (fun a ha => ⟨((hdisj_hdr actCntSlot (by simp)).1 a ha).2.1,
          ((hdisj_hdr actCntSlot (by simp)).1 a ha).2.2.1⟩)
        (fun a ha => ⟨((hdisj_hdr actPtr (by simp)).1 a ha).2.1,
          ((hdisj_hdr actPosPtr (by simp)).1 a ha).2.1,
          ((hdisj_hdr actPtr (by simp)).1 a ha).2.2.1,
          ((hdisj_hdr actPosPtr (by simp)).1 a ha).2.2.1,
          hcnt_ne_ptrs actPtr (by simp), hcnt_ne_ptrs actPosPtr (by simp)⟩)
        hact_old10 (hdv10.trans hd'0)
        ⟨hfit_s actPtr (by simp), hfit_s actPosPtr (by simp), hfit_s actCntSlot (by simp)⟩
        ⟨hf_a, hf_ap⟩
      exact ⟨y, (e11.branch_pos hc).mono (by omega), by_, rry, hact_y, fmy⟩
    · have hnc : ¬(Cond.eq rVal rZero).Holds x10 := by
        rw [Cond.holds_eq, hrv10, h0_10]
        omega
      have e11 := exec_nop_step (w := w) rVal x10
      have hact_y : ActInv cap (x10.mem (base + actCntSlot)) (fun i => x10.mem (aB + i))
          (fun u => x10.mem (apB + u)) (fun u => x10.mem (dB + u)) :=
        hact_old.of_pos_iff hcnt10 ha_eq hap_eq fun u hu => by
          by_cases huv : u = v
          · subst huv
            rw [hdv10]
            omega
          · rw [hd_other10 u hu huv]
      exact ⟨x10, (e11.branch_neg hnc).mono (by omega), b10, fun _ _ _ _ _ => rfl, hact_y,
        fun _ _ _ _ => rfl⟩
  obtain ⟨y, e11, by_, rry, hact_y10, fmy⟩ := hact_br
  have he_exec : ExecWithin w
      (adjHRemSideCode degPtr posPtr adjPtr actPtr actPosPtr actCntSlot vReg) x y 78 :=
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq
      (e10.seq e11)))))))))).mono (by omega)
  clear e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have hframe_all : ∀ a, a ≠ base + actCntSlot → a ≠ dB + v →
      (∀ k < maxE, a ≠ pB + k) → (∀ t < cap * betaScan, a ≠ adjB + t) →
      (∀ i < cap, a ≠ aB + i) → (∀ u < cap, a ≠ apB + u) → y.mem a = x.mem a :=
    fun a h1' h2' h3' h4' h5' h6' =>
      (fmy a h1' h5' h6').trans (hfm10 a h2' (h4' _ hp_slot_lt) (h3' hLast hhLast_lt))
  have hd_eq10 : ∀ u < cap, y.mem (dB + u) = x10.mem (dB + u) := fun u hu =>
    fmy _ ((hdisj_hdr actCntSlot (by simp)).1 u hu).1.symm
      (fun i hi => (hdisj_arr.2.2.2 u hu i hi).1) (fun u' hu' => (hdisj_arr.2.2.2 u hu u' hu').2.1)
  have hdv_y : y.mem (dB + v) = d' := (hd_eq10 v hv_lt).trans hdv10
  have hd_other : ∀ u < cap, u ≠ v → y.mem (dB + u) = x.mem (dB + u) := fun u hu hne =>
    hframe_all _ ((hdisj_hdr actCntSlot (by simp)).1 u hu).1.symm (by omega)
      (fun k hk => (hdisj_arr.1 u hu k hk).1) (fun t ht => (hdisj_arr.2.1 u hu t ht).1)
      (fun i hi => (hdisj_arr.2.2.2 u hu i hi).1) (fun u' hu' => (hdisj_arr.2.2.2 u hu u' hu').2.1)
  have hsc_eq : ∀ u < cap, y.mem (scB + u) = x.mem (scB + u) := fun u hu =>
    hframe_all _ ((hdisj_hdr actCntSlot (by simp)).1 u hu).2.2.2.symm
      (hdisj_arr.2.2.2 v hv_lt u hu).2.2.1.symm
      (fun k hk => (hdisj_arr.1 u hu k hk).2.2.2) (fun t ht => (hdisj_arr.2.1 u hu t ht).2.2.2)
      (fun i hi => (hdisj_arr.2.2.2 i hi u hu).2.2.2.2.1.symm)
      (fun u' hu' => (hdisj_arr.2.2.2 u' hu' u hu).2.2.2.2.2.symm)
  have hact_y : ActInv cap (y.mem (base + actCntSlot)) (fun i => y.mem (aB + i))
      (fun u => y.mem (apB + u)) (fun u => y.mem (dB + u)) :=
    hact_y10.of_eq rfl (fun _ _ => rfl) (fun _ _ => rfl) hd_eq10
  have hadj_vp_y : y.mem (adjB + (v * betaScan + p)) = hLast + 1 :=
    (fmy _ ((hdisj_hdr actCntSlot (by simp)).2.2 _ hp_slot_lt).symm
      (fun i hi => (hdisj_arr.2.1 i hi _ hp_slot_lt).2.1.symm)
      (fun u hu => (hdisj_arr.2.1 u hu _ hp_slot_lt).2.2.1.symm)).trans
    ((fm10 _ (hdisj_arr.2.2.1 hLast hhLast_lt _ hp_slot_lt).symm).trans madj8)
  have hpos_last_y : y.mem (pB + hLast) = p :=
    (fmy _ ((hdisj_hdr actCntSlot (by simp)).2.1 hLast hhLast_lt).symm
      (fun i hi => (hdisj_arr.1 i hi hLast hhLast_lt).2.1.symm)
      (fun u hu => (hdisj_arr.1 u hu hLast hhLast_lt).2.2.1.symm)).trans mp10
  have hadj_other : ∀ t < cap * betaScan, t ≠ v * betaScan + p →
      y.mem (adjB + t) = x.mem (adjB + t) := fun t ht hne =>
    (fmy _ ((hdisj_hdr actCntSlot (by simp)).2.2 t ht).symm
      (fun i hi => (hdisj_arr.2.1 i hi t ht).2.1.symm)
      (fun u hu => (hdisj_arr.2.1 u hu t ht).2.2.1.symm)).trans
    (hfm10 _ (hdisj_arr.2.1 v hv_lt t ht).1.symm (by omega)
      (hdisj_arr.2.2.1 hLast hhLast_lt t ht).symm)
  have hpos_other : ∀ k < maxE, k ≠ hLast → y.mem (pB + k) = x.mem (pB + k) := fun k hk hne =>
    (fmy _ ((hdisj_hdr actCntSlot (by simp)).2.1 k hk).symm
      (fun i hi => (hdisj_arr.1 i hi k hk).2.1.symm)
      (fun u hu => (hdisj_arr.1 u hu k hk).2.2.1.symm)).trans
    (hfm10 _ (hdisj_arr.1 v hv_lt k hk).1.symm (hdisj_arr.2.2.1 k hk _ hp_slot_lt) (by omega))
  have hadj_y : AdjSideInv cap maxE betaScan (fun t => y.mem (adjB + t)) (fun k => y.mem (pB + k))
      (fun u => y.mem (dB + u)) (fun u => y.mem (scB + u)) endSelf (Function.update inH h 0) := {
    deg_le := fun u hu => by
      by_cases huv : u = v
      · subst huv
        rw [hdv_y]
        omega
      · rw [hd_other u hu huv]
        exact hadj_old.deg_le u hu
    scan_ge := fun u hu => by
      rw [hsc_eq u hu]
      by_cases huv : u = v
      · subst huv
        rw [hdv_y]
        have := hadj_old.scan_ge u hu
        omega
      · rw [hd_other u hu huv]
        exact hadj_old.scan_ge u hu
    scan_le := fun u hu => (hsc_eq u hu).symm ▸ hadj_old.scan_le u hu
    adj_valid := fun u hu q hq => by
      have hq_old : q < x.mem (dB + u) := by
        by_cases huv : u = v
        · subst huv
          rw [hdv_y] at hq
          omega
        · rwa [hd_other u hu huv] at hq
      have hdeg_u := hadj_old.deg_le u hu
      have huq_lt : u * betaScan + q < cap * betaScan := by stride_omega
      by_cases hcase : u = v ∧ q = p
      · rcases hcase with ⟨rfl, rfl⟩
        have hlast_ne_h : hLast ≠ h := fun heq => by
          subst heq
          rw [hdv_y] at hq
          omega
        exact ⟨hLast, hhLast_lt, hadj_vp_y, by simp [hlast_ne_h, hin_last], hend_last, hpos_last_y⟩
      · have hidx_ne : u * betaScan + q ≠ v * betaScan + p := fun heq =>
          hcase (Nat.mul_add_inj_right (lt_of_lt_of_le hq_old hdeg_u)
            (lt_of_lt_of_le hpos_h.2.1 hd_le_b) heq)
        obtain ⟨k, hk_lt, hadj_k, hin_k, hend_k, hpos_k⟩ := hadj_old.adj_valid u hu q hq_old
        have hk_ne_h : k ≠ h := fun heq => by
          subst heq
          exact hcase ⟨hend_k.symm.trans hend_h, hpos_k.symm⟩
        have hk_ne_last : k ≠ hLast := fun heq => by
          subst heq
          have huv : u = v := hend_k.symm.trans hend_last
          subst huv
          rw [hdv_y] at hq
          omega
        exact ⟨k, hk_lt, (hadj_other _ huq_lt hidx_ne).trans hadj_k, by simp [hk_ne_h, hin_k],
          hend_k, (hpos_other k hk_lt hk_ne_last).trans hpos_k⟩
    pos_valid := fun k hk_lt hin_k => by
      have hk_ne_h : k ≠ h := fun heq => by
        subst heq
        simp at hin_k
      simp only [Function.update_of_ne hk_ne_h] at hin_k
      by_cases hkl : k = hLast
      · rw [hkl]
        have hlast_ne_h : hLast ≠ h := hkl ▸ hk_ne_h
        have hp_lt_d' : p < d' := by
          by_contra hge
          have hpeq : p = d' := by omega
          have : hLast + 1 = h + 1 := by rw [← hadj_last, ← hpeq, hpos_h.2.2]
          exact hlast_ne_h (by omega)
        rw [hend_last, hpos_last_y, hdv_y, hadj_vp_y]
        exact ⟨hv_lt, hp_lt_d', rfl⟩
      · obtain ⟨he_lt, hp_lt, hadj_k⟩ := hadj_old.pos_valid k hk_lt hin_k
        have hdeg_e := hadj_old.deg_le _ he_lt
        have hidx_lt : endSelf k * betaScan + x.mem (pB + k) < cap * betaScan := by stride_omega
        have hidx_ne : endSelf k * betaScan + x.mem (pB + k) ≠ v * betaScan + p := fun heq => by
          have : k + 1 = h + 1 := by rw [← hadj_k, heq, hpos_h.2.2]
          exact hk_ne_h (by omega)
        rw [hpos_other k hk_lt hkl, hadj_other _ hidx_lt hidx_ne]
        refine ⟨he_lt, ?_, hadj_k⟩
        by_cases hev : endSelf k = v
        · rw [hev, hdv_y]
          rw [hev] at hp_lt
          have hp_ne_d' : x.mem (pB + k) ≠ d' := fun heq => by
            have : k + 1 = hLast + 1 := by rw [← hadj_k, hev, heq, hadj_last]
            exact hkl (by omega)
          omega
        · rw [hd_other _ he_lt hev]
          exact hp_lt
  }
  exact ⟨y, he_exec, by_, fun i hi1 hi2 hi3 hi4 hi5 hi6 =>
      (rry i hi1 hi2 hi3 hi4).trans (hrr10 i hi1 hi2 hi3 hi4 hi5 hi6),
    hadj_y, hact_y, hd_pos, hdv_y, hd_other,
    fun q hq => hadj_other _ (by omega) (by omega), hframe_all⟩

private theorem SubgraphInv.adjLeft {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem) :
    AdjSideInv P.nL P.maxEdges P.betaScan
      (fun t => mem (aAdjHL P base + t)) (fun k => mem (aPosHL P base + k))
      (fun u => mem (aDegHL P base + u)) (fun u => mem (aScanDegL P base + u))
      (fun k => mem (aUEnd P base + k)) (fun k => mem (aInH P base + k)) where
  deg_le u hu := hs.degHL_le ⟨u, hu⟩
  scan_ge u hu := hs.scanDegL_ge ⟨u, hu⟩
  scan_le u hu := hs.scanDegL_le ⟨u, hu⟩
  adj_valid u hu p hlt := by
    obtain ⟨h, ha, hi, he, hp'⟩ := hs.adjHL_valid ⟨u, hu⟩ p hlt
    exact ⟨h.val, h.isLt, by simpa only [Nat.add_assoc] using ha, hi, he, hp'⟩
  pos_valid h hh hi := by
    have hp' := hs.posHL_valid ⟨h, hh⟩ hi
    exact ⟨(hp.ends_lt ⟨h, hh⟩ (hs.inH_alive ⟨h, hh⟩ hi)).1, hp'.1,
      by simpa only [Nat.add_assoc] using hp'.2⟩

private theorem SubgraphInv.adjRight {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem) :
    AdjSideInv P.nR P.maxEdges P.betaScan
      (fun t => mem (aAdjHR P base + t)) (fun k => mem (aPosHR P base + k))
      (fun v => mem (aDegHR P base + v)) (fun v => mem (aScanDegR P base + v))
      (fun k => mem (aVEnd P base + k)) (fun k => mem (aInH P base + k)) where
  deg_le v hv := hs.degHR_le ⟨v, hv⟩
  scan_ge v hv := hs.scanDegR_ge ⟨v, hv⟩
  scan_le v hv := hs.scanDegR_le ⟨v, hv⟩
  adj_valid v hv p hlt := by
    obtain ⟨h, ha, hi, he, hp'⟩ := hs.adjHR_valid ⟨v, hv⟩ p hlt
    exact ⟨h.val, h.isLt, by simpa only [Nat.add_assoc] using ha, hi, he, hp'⟩
  pos_valid h hh hi := by
    have hp' := hs.posHR_valid ⟨h, hh⟩ hi
    exact ⟨(hp.ends_lt ⟨h, hh⟩ (hs.inH_alive ⟨h, hh⟩ hi)).2, hp'.1,
      by simpa only [Nat.add_assoc] using hp'.2⟩

private theorem SubgraphInv.actLeft {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    ActInv P.nL (mem (base + sActLCnt)) (fun i => mem (aActL P base + i))
      (fun u => mem (aActLPos P base + u)) (fun u => mem (aDegHL P base + u)) where
  cnt_le := hs.actLCnt_le
  act_valid i hi := by
    obtain ⟨u, h1, h2, h3⟩ := hs.actL_valid i hi
    exact ⟨h1.symm ▸ u.isLt, h1.symm ▸ h2, h1.symm ▸ h3⟩
  pos_valid u hu := hs.actLPos_valid ⟨u, hu⟩

private theorem SubgraphInv.actRight {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    ActInv P.nR (mem (base + sActRCnt)) (fun i => mem (aActR P base + i))
      (fun v => mem (aActRPos P base + v)) (fun v => mem (aDegHR P base + v)) where
  cnt_le := hs.actRCnt_le
  act_valid i hi := by
    obtain ⟨v, h1, h2, h3⟩ := hs.actR_valid i hi
    exact ⟨h1.symm ▸ v.isLt, h1.symm ▸ h2, h1.symm ▸ h3⟩
  pos_valid v hv := hs.actRPos_valid ⟨v, hv⟩

private theorem SubgraphInv.ovLStack {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    StackInv P.nL (mem (base + sOvLLen)) (fun i => mem (aOvStackL P base + i))
      (fun u => mem (aInOvL P base + u)) :=
  ⟨hs.ovLLen_le, hs.ovL_mem, hs.ovL_nodup, fun u hu => hs.inOvL_iff ⟨u, hu⟩⟩

private theorem SubgraphInv.ovRStack {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    StackInv P.nR (mem (base + sOvRLen)) (fun i => mem (aOvStackR P base + i))
      (fun v => mem (aInOvR P base + v)) :=
  ⟨hs.ovRLen_le, hs.ovR_mem, hs.ovR_nodup, fun v hv => hs.inOvR_iff ⟨v, hv⟩⟩

private theorem SubgraphInv.scLStack {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    StackInv P.nL (mem (base + sScLLen)) (fun i => mem (aScStackL P base + i))
      (fun u => mem (aInScL P base + u)) :=
  ⟨hs.scLLen_le, hs.scL_mem, hs.scL_nodup, fun u hu => hs.inScL_iff ⟨u, hu⟩⟩

private theorem SubgraphInv.scRStack {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    StackInv P.nR (mem (base + sScRLen)) (fun i => mem (aScStackR P base + i))
      (fun v => mem (aInScR P base + v)) :=
  ⟨hs.scRLen_le, hs.scR_mem, hs.scR_nodup, fun v hv => hs.inScR_iff ⟨v, hv⟩⟩

private theorem SubgraphInv.of_parts {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hbool : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 0 ∨ mem (aInH P base + h.val) = 1)
    (hal : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 1 → mem (aAlive P base + h.val) = 1)
    (hnum : mem (base + sNumH) = (Finset.univ.filter fun h : Fin P.maxEdges =>
      mem (aInH P base + h.val) = 1).card)
    (hL : AdjSideInv P.nL P.maxEdges P.betaScan (fun t => mem (aAdjHL P base + t))
      (fun k => mem (aPosHL P base + k)) (fun u => mem (aDegHL P base + u))
      (fun u => mem (aScanDegL P base + u)) (fun k => mem (aUEnd P base + k))
      (fun k => mem (aInH P base + k)))
    (hR : AdjSideInv P.nR P.maxEdges P.betaScan (fun t => mem (aAdjHR P base + t))
      (fun k => mem (aPosHR P base + k)) (fun v => mem (aDegHR P base + v))
      (fun v => mem (aScanDegR P base + v)) (fun k => mem (aVEnd P base + k))
      (fun k => mem (aInH P base + k)))
    (haL : ActInv P.nL (mem (base + sActLCnt)) (fun i => mem (aActL P base + i))
      (fun u => mem (aActLPos P base + u)) (fun u => mem (aDegHL P base + u)))
    (haR : ActInv P.nR (mem (base + sActRCnt)) (fun i => mem (aActR P base + i))
      (fun v => mem (aActRPos P base + v)) (fun v => mem (aDegHR P base + v)))
    (hoL : StackInv P.nL (mem (base + sOvLLen)) (fun i => mem (aOvStackL P base + i))
      (fun u => mem (aInOvL P base + u)))
    (hoR : StackInv P.nR (mem (base + sOvRLen)) (fun i => mem (aOvStackR P base + i))
      (fun v => mem (aInOvR P base + v)))
    (hsL : StackInv P.nL (mem (base + sScLLen)) (fun i => mem (aScStackL P base + i))
      (fun u => mem (aInScL P base + u)))
    (hsR : StackInv P.nR (mem (base + sScRLen)) (fun i => mem (aScStackR P base + i))
      (fun v => mem (aInScR P base + v))) :
    SubgraphInv P base mem where
  inH_bool := hbool
  inH_alive := hal
  numH_eq := hnum
  degHL_le u := hL.deg_le u.val u.isLt
  degHR_le v := hR.deg_le v.val v.isLt
  scanDegL_ge u := hL.scan_ge u.val u.isLt
  scanDegL_le u := hL.scan_le u.val u.isLt
  scanDegR_ge v := hR.scan_ge v.val v.isLt
  scanDegR_le v := hR.scan_le v.val v.isLt
  adjHL_valid u p hp := by
    obtain ⟨h, hh, h1, h2, h3, h4⟩ := hL.adj_valid u.val u.isLt p hp
    exact ⟨⟨h, hh⟩, by simpa only [Nat.add_assoc] using h1, h2, h3, h4⟩
  posHL_valid h hh :=
    let p := hL.pos_valid h.val h.isLt hh
    ⟨p.2.1, by simpa only [Nat.add_assoc] using p.2.2⟩
  adjHR_valid v p hp := by
    obtain ⟨h, hh, h1, h2, h3, h4⟩ := hR.adj_valid v.val v.isLt p hp
    exact ⟨⟨h, hh⟩, by simpa only [Nat.add_assoc] using h1, h2, h3, h4⟩
  posHR_valid h hh :=
    let p := hR.pos_valid h.val h.isLt hh
    ⟨p.2.1, by simpa only [Nat.add_assoc] using p.2.2⟩
  actLCnt_le := haL.cnt_le
  actL_valid i hi := by
    obtain ⟨h1, h2, h3⟩ := haL.act_valid i hi
    exact ⟨⟨_, h1⟩, rfl, h2, h3⟩
  actLPos_valid u := haL.pos_valid u.val u.isLt
  actRCnt_le := haR.cnt_le
  actR_valid j hj := by
    obtain ⟨h1, h2, h3⟩ := haR.act_valid j hj
    exact ⟨⟨_, h1⟩, rfl, h2, h3⟩
  actRPos_valid v := haR.pos_valid v.val v.isLt
  ovLLen_le := hoL.len_le
  ovL_mem := hoL.mem_valid
  ovL_nodup := hoL.nodup
  inOvL_iff u := hoL.flag_iff u.val u.isLt
  ovRLen_le := hoR.len_le
  ovR_mem := hoR.mem_valid
  ovR_nodup := hoR.nodup
  inOvR_iff v := hoR.flag_iff v.val v.isLt
  scLLen_le := hsL.len_le
  scL_mem := hsL.mem_valid
  scL_nodup := hsL.nodup
  inScL_iff u := hsL.flag_iff u.val u.isLt
  scRLen_le := hsR.len_le
  scR_mem := hsR.mem_valid
  scR_nodup := hsR.nodup
  inScR_iff v := hsR.flag_iff v.val v.isLt

private theorem exec_maybePushScCode
    {w base scanPtr degPtr flagPtr stackPtr lenSlot cap v gamma scB dB fB sB : ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rBase ∧ vReg ≠ rZero ∧
      vReg ≠ rOne ∧ vReg ≠ rGamma)
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hg_reg : x.regs rGamma = gamma) (hv_lt : v < cap)
    (hptrs : x.mem (base + scanPtr) = scB ∧ x.mem (base + degPtr) = dB ∧
      x.mem (base + flagPtr) = fB ∧ x.mem (base + stackPtr) = sB)
    (hdisj_sf : ∀ a b, a < cap → b < cap → sB + a ≠ fB + b)
    (hdisj_len : ∀ a < cap, base + lenSlot ≠ sB + a ∧ base + lenSlot ≠ fB + a)
    (hdisj_ptrs : ∀ a < cap, base + flagPtr ≠ fB + a ∧ base + stackPtr ≠ fB + a ∧
      base + flagPtr ≠ sB + a ∧ base + stackPtr ≠ sB + a ∧
      base + lenSlot ≠ base + flagPtr ∧ base + lenSlot ≠ base + stackPtr)
    (hs : StackInv cap (x.mem (base + lenSlot)) (fun i => x.mem (sB + i)) (fun u => x.mem (fB + u)))
    (hfit_s : Fits w (base + scanPtr) ∧ Fits w (base + degPtr) ∧ Fits w (base + flagPtr) ∧
      Fits w (base + stackPtr) ∧ Fits w (base + lenSlot))
    (hfit_a : Fits w (scB + cap) ∧ Fits w (dB + cap) ∧ Fits w (fB + cap) ∧ Fits w (sB + cap))
    (hfit_diff : Fits w (x.mem (scB + v) - x.mem (dB + v))) :
    ∃ y : Data 48,
      ExecWithin w (maybePushScCode scanPtr degPtr flagPtr stackPtr lenSlot vReg) x y 40 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → y.regs i = x.regs i) ∧
      StackInv cap (y.mem (base + lenSlot)) (fun i => y.mem (sB + i)) (fun u => y.mem (fB + u)) ∧
      (gamma < x.mem (scB + v) - x.mem (dB + v) → y.mem (fB + v) = 1) ∧
      (x.mem (fB + v) = 1 → y.mem (fB + v) = 1) ∧
      y.mem (base + lenSlot) ≤ x.mem (base + lenSlot) + 1 ∧
      (∀ a, a ≠ base + lenSlot → a ≠ fB + v → (∀ i < cap, a ≠ sB + i) →
        y.mem a = x.mem a) := by
  obtain ⟨hpsc, hpd, hpf, hps⟩ := hptrs
  obtain ⟨hf_sc, hf_d, hf_f, hf_s, hf_l⟩ := hfit_s
  obtain ⟨ha_sc, ha_d, ha_f, ha_s⟩ := hfit_a
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := scanPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 hb hv_reg hf_sc (hpsc.symm ▸ by fits)
  rw [hpsc] at rv1
  have hv1 : x1.regs vReg = v := (rr1 vReg hv_ne.1 hv_ne.2.1).trans hv_reg
  obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (dst := rVal2) (idx := vReg)
    (by decide) hv_ne.1 b1 hv1 hf_d ((m1 ▸ hpd).symm ▸ by fits)
  rw [m1, hpd] at rv2
  have hrv1_2 : x2.regs rVal = x.mem (scB + v) := (rr2 rVal (by decide) (by decide)).trans rv1
  let x3 := x2.set rVal (x.mem (scB + v) - x.mem (dB + v))
  have e3 : ExecWithin w (ram[ rVal ← rVal - rVal2 ] : Code .standard 48) x2 x3 1 := by
    refine WP.execWithin ?_
    wram_exec [hrv1_2, rv2, hfit_diff]
    rfl
  have hrr3 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → x3.regs i = x.regs i :=
    fun i h1' h2' h3' => by
      dsimp only [x3, Data.set]
      rw [Function.update_of_ne h2']
      exact (rr2 i h1' h3').trans (rr1 i h1' h2')
  have hg3 : x3.regs rGamma = gamma :=
    (hrr3 rGamma (by decide) (by decide) (by decide)).trans hg_reg
  have hm3 : x3.mem = x.mem := m2.trans m1
  by_cases hgt : gamma < x.mem (scB + v) - x.mem (dB + v)
  · have hc : (Cond.lt rGamma rVal).Holds x3 := by
      rw [Cond.holds_lt, hg3]
      simpa [x3] using hgt
    obtain ⟨y, e4, by_, rry, hsy, hfv1, hlen_le, fmy⟩ := exec_pushStackCode (w := w) (base := base)
      (flagPtrSlot := flagPtr) (stackPtrSlot := stackPtr) (lenSlot := lenSlot) (cap := cap) (v := v)
      (sBase := sB) (fBase := fB) (vReg := vReg)
      ⟨hv_ne.1, hv_ne.2.1, hv_ne.2.2.2.1, hv_ne.2.2.2.2.1, hv_ne.2.2.2.2.2.1⟩
      (by wram_simp [x3, b2])
      ((hrr3 rZero (by decide) (by decide) (by decide)).trans h0)
      ((hrr3 rOne (by decide) (by decide) (by decide)).trans h1)
      ((hrr3 vReg hv_ne.1 hv_ne.2.1 hv_ne.2.2.1).trans hv_reg)
      hv_lt (hm3 ▸ hps) (hm3 ▸ hpf)
      hdisj_sf hdisj_len hdisj_ptrs (hm3 ▸ hs) ⟨hf_f, hf_s, hf_l⟩ ⟨ha_f, ha_s⟩
    rw [hm3] at hlen_le fmy
    refine ⟨y, (e1.seq (e2.seq (e3.seq (e4.branch_pos hc)))).mono (by omega), by_,
      fun i hi1 hi2 hi3 => (rry i hi1 hi2).trans (hrr3 i hi1 hi2 hi3),
      hsy, fun _ => hfv1, fun _ => hfv1, hlen_le, fmy⟩
  · have hnc : ¬(Cond.lt rGamma rVal).Holds x3 := by
      rw [Cond.holds_lt, hg3]
      simpa [x3] using hgt
    have e4 := exec_nop_step (w := w) rVal x3
    refine ⟨x3, (e1.seq (e2.seq (e3.seq (e4.branch_neg hnc)))).mono (by omega),
      by wram_simp [x3, b2], hrr3,
      hm3 ▸ hs, fun hc => absurd hc hgt, fun h1' => hm3 ▸ h1',
      hm3 ▸ Nat.le_succ _, fun _ _ _ _ => congrFun hm3 _⟩

/-! ### Section 4.8B: EDCS Maintenance (`addToH`, `removeFromH`, Lazy Scans, Outer Loop) -/

/-- Union of memory intervals writable by EDCS subgraph maintenance routines. -/
@[expose] def MaintMod (P : Params) (base a : ℕ) : Prop :=
  (base + 11 ≤ a ∧ a ≤ base + 17) ∨
  (aInH P base ≤ a ∧ a < aInH P base + P.maxEdges) ∨
  (aPosHL P base ≤ a ∧ a < aPosHR P base + P.maxEdges) ∨
  (aDegHL P base ≤ a ∧ a < aMatchL P base) ∨
  (aOvStackL P base ≤ a ∧ a < aRightBase P base) ∨
  (aDegHR P base ≤ a ∧ a < aMatchR P base) ∨
  (aOvStackR P base ≤ a ∧ a < aHK P base)

attribute [local wram_arith] MaintMod

/-- Frame predicate: every address outside `MaintMod` is unchanged. -/
@[expose] def MaintFrame (P : Params) (base : ℕ) (mem mem' : ℕ → ℕ) : Prop :=
  ∀ a, ¬MaintMod P base a → mem' a = mem a

/-- Reflexivity of `MaintFrame`. -/
theorem MaintFrame.refl {P : Params} {base : ℕ} {mem : ℕ → ℕ} :
    MaintFrame P base mem mem := fun _ _ => rfl

/-- Transitivity of `MaintFrame`. -/
theorem MaintFrame.trans {P : Params} {base : ℕ} {m1 m2 m3 : ℕ → ℕ}
    (h1 : MaintFrame P base m1 m2) (h2 : MaintFrame P base m2 m3) :
    MaintFrame P base m1 m3 := fun a ha => (h2 a ha).trans (h1 a ha)

/-- `MaintFrame` preserves the immutable header invariant `HdrInv`. -/
theorem MaintFrame.hdr {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hf : MaintFrame P base mem mem') (hh : HdrInv P base mem) : HdrInv P base mem' := by
  have heq : ∀ s, (s < 8 ∨ (21 ≤ s ∧ s ≤ 57)) → mem' (base + s) = mem (base + s) :=
    fun s hs => hf _ (by wram_omega)
  exact ⟨(heq 0 (by omega)).trans hh.hNL, (heq 1 (by omega)).trans hh.hNR,
    (heq 2 (by omega)).trans hh.hMaxE, (heq 3 (by omega)).trans hh.hBeta,
    (heq 4 (by omega)).trans hh.hBetaScan, (heq 5 (by omega)).trans hh.hGamma,
    (heq 6 (by omega)).trans hh.hPhasesK, (heq 7 (by omega)).trans hh.hEpochR,
    fun s h1 h2 => (heq s (Or.inr ⟨h1, h2⟩)).trans (hh.hPtr s h1 h2)⟩

/-- `MaintFrame` preserves the graph handle-pool and adjacency-list invariant `PoolInv`. -/
theorem MaintFrame.pool {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hf : MaintFrame P base mem mem') (hp : PoolInv P base mem) : PoolInv P base mem' := by
  refine hp.of_eq ⟨hf _ (by wram_omega), hf _ (by wram_omega), hf _ (by wram_omega)⟩ (fun h => ?_)
    (fun u => ?_) (fun v => ?_)
  · have hh := h.isLt
    exact ⟨hf _ (by wram_omega), hf _ (by wram_omega), hf _ (by wram_omega), hf _ (by wram_omega),
      hf _ (by wram_omega), hf _ (by wram_omega), hf _ (by wram_omega), hf _ (by wram_omega)⟩
  · have := u.isLt
    exact hf _ (by wram_omega)
  · have := v.isLt
    exact hf _ (by wram_omega)

/-- `MaintFrame` leaves all memory addresses outside the allocated block `[base, base + P.space)`
unchanged. -/
theorem MaintFrame.outside {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hf : MaintFrame P base mem mem') {a : ℕ}
    (ha : ¬Block.Owns { base := base, length := P.space } a) : mem' a = mem a := by
  refine hf a fun hm => ha ?_
  have h2lb : 2 * P.nL * P.betaScan = 2 * (P.nL * P.betaScan) := Nat.mul_assoc 2 P.nL P.betaScan
  simp only [Block.Owns]
  wram_omega

private theorem fits_aHK {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base)) :
    Fits w (aHK P base) := by
  have h2lb : 2 * P.nL * P.betaScan = 2 * (P.nL * P.betaScan) := Nat.mul_assoc 2 P.nL P.betaScan
  wram_omega

private theorem fits_hdr {P : Params} {w base s : ℕ} (hw : Fits w (P.wordBound base))
    (hs : s < 64) : Fits w (base + s) := by
  wram_omega

private theorem sum_deg_sq_inc {n a v : ℕ} {mx my : ℕ → ℕ}
    (hv : v < n) (hdv : my (a + v) = mx (a + v) + 1)
    (hdo : ∀ i < n, i ≠ v → my (a + i) = mx (a + i)) :
    ∑ i : Fin n, (my (a + i.val)) ^ 2 =
      (∑ i : Fin n, (mx (a + i.val)) ^ 2) + (2 * mx (a + v) + 1) := by
  have heq : (∑ i : Fin n, (my (a + i.val)) ^ 2) =
      ∑ i : Fin n, (if i = ⟨v, hv⟩ then mx (a + v) + 1 else mx (a + i.val)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      by_cases h' : i = ⟨v, hv⟩
      · subst h'
        simp [hdv]
      · simp [h', hdo i.val i.isLt (fun hc => h' (Fin.ext hc))]
  rw [heq]
  exact sum_update_inc_sq (fun i : Fin n => mx (a + i.val)) ⟨v, hv⟩

private theorem sum_deg_sq_dec {n a v : ℕ} {mx my : ℕ → ℕ}
    (hv : v < n) (hd_pos : 1 ≤ mx (a + v)) (hdv : my (a + v) = mx (a + v) - 1)
    (hdo : ∀ i < n, i ≠ v → my (a + i) = mx (a + i)) :
    (∑ i : Fin n, (my (a + i.val)) ^ 2) + (2 * mx (a + v) - 1) =
      ∑ i : Fin n, (mx (a + i.val)) ^ 2 := by
  have heq : (∑ i : Fin n, (my (a + i.val)) ^ 2) =
      ∑ i : Fin n, (if i = ⟨v, hv⟩ then mx (a + v) - 1 else mx (a + i.val)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      by_cases h' : i = ⟨v, hv⟩
      · subst h'
        simp [hdv]
      · simp [h', hdo i.val i.isLt (fun hc => h' (Fin.ext hc))]
  rw [heq]
  exact sum_update_dec_sq (fun i : Fin n => mx (a + i.val)) ⟨v, hv⟩ hd_pos

private theorem sum_scan_diff_dec {n aSc aD v : ℕ} {mx my : ℕ → ℕ}
    (hv : v < n) (hdv : my (aD + v) = mx (aD + v) - 1)
    (hdo : ∀ i < n, i ≠ v → my (aD + i) = mx (aD + i))
    (hsc : ∀ i < n, my (aSc + i) = mx (aSc + i)) :
    ∑ i : Fin n, (my (aSc + i.val) - my (aD + i.val)) ≤
      (∑ i : Fin n, (mx (aSc + i.val) - mx (aD + i.val))) + 1 := by
  have heq : (∑ i : Fin n, (my (aSc + i.val) - my (aD + i.val))) =
      ∑ i : Fin n, (if i = ⟨v, hv⟩ then mx (aSc + v) - (mx (aD + v) - 1)
        else mx (aSc + i.val) - mx (aD + i.val)) :=
    Finset.sum_congr rfl fun i _ => by
      by_cases h' : i = ⟨v, hv⟩
      · subst h'
        simp [hsc v hv, hdv]
      · simp [h', hsc i.val i.isLt, hdo i.val i.isLt (fun hc => h' (Fin.ext hc))]
  have hsat := sum_update_at
    (fun i : Fin n => mx (aSc + i.val) - mx (aD + i.val)) ⟨v, hv⟩
    (mx (aSc + v) - (mx (aD + v) - 1))
  dsimp only at hsat
  omega

private theorem potMaint_addToH {P : Params} {base u v : ℕ} {mx my : ℕ → ℕ}
    (hu : u < P.nL) (hv : v < P.nR)
    (hnumG : my (base + sNumG) = mx (base + sNumG))
    (hnumH : my (base + sNumH) = mx (base + sNumH) + 1)
    (hnumH_lt : mx (base + sNumH) < mx (base + sNumG))
    (hdu : my (aDegHL P base + u) = mx (aDegHL P base + u) + 1)
    (hdv : my (aDegHR P base + v) = mx (aDegHR P base + v) + 1)
    (hdLo : ∀ u' < P.nL, u' ≠ u → my (aDegHL P base + u') = mx (aDegHL P base + u'))
    (hdRo : ∀ v' < P.nR, v' ≠ v → my (aDegHR P base + v') = mx (aDegHR P base + v'))
    (hscL : ∀ u' < P.nL, my (aScanDegL P base + u') - my (aDegHL P base + u') ≤
      mx (aScanDegL P base + u') - mx (aDegHL P base + u'))
    (hscR : ∀ v' < P.nR, my (aScanDegR P base + v') - my (aDegHR P base + v') ≤
      mx (aScanDegR P base + v') - mx (aDegHR P base + v'))
    (hovL : my (base + sOvLLen) ≤ mx (base + sOvLLen) + 1)
    (hovR : my (base + sOvRLen) ≤ mx (base + sOvRLen) + 1)
    (hscLL : my (base + sScLLen) = mx (base + sScLLen))
    (hscRL : my (base + sScRLen) = mx (base + sScRLen))
    (hsum_lt : mx (aDegHL P base + u) + mx (aDegHR P base + v) < P.betaScan) :
    320 + memPotMaint P base my ≤ memPotMaint P base mx := by
  have hsumL_sq := sum_deg_sq_inc hu hdu hdLo
  have hsumR_sq := sum_deg_sq_inc hv hdv hdRo
  have hscL_sum : ∑ u' : Fin P.nL, (my (aScanDegL P base + u'.val) - my (aDegHL P base + u'.val)) ≤
      ∑ u' : Fin P.nL, (mx (aScanDegL P base + u'.val) - mx (aDegHL P base + u'.val)) :=
    Finset.sum_le_sum fun u' _ => hscL u'.val u'.isLt
  have hscR_sum : ∑ v' : Fin P.nR, (my (aScanDegR P base + v'.val) - my (aDegHR P base + v'.val)) ≤
      ∑ v' : Fin P.nR, (mx (aScanDegR P base + v'.val) - mx (aDegHR P base + v'.val)) :=
    Finset.sum_le_sum fun v' _ => hscR v'.val v'.isLt
  have hphi_drop : ((P.beta + P.betaScan) * (my (base + sNumG) - my (base + sNumH)) +
      (∑ u' : Fin P.nL, (my (aDegHL P base + u'.val)) ^ 2) +
      (∑ v' : Fin P.nR, (my (aDegHR P base + v'.val)) ^ 2)) + P.deltaGap ≤
      (P.beta + P.betaScan) * (mx (base + sNumG) - mx (base + sNumH)) +
      (∑ u' : Fin P.nL, (mx (aDegHL P base + u'.val)) ^ 2) +
      (∑ v' : Fin P.nR, (mx (aDegHR P base + v'.val)) ^ 2) := by
    rw [hnumG, hnumH, hsumL_sq, hsumR_sq]
    have hsub : mx (base + sNumG) - mx (base + sNumH) =
        (mx (base + sNumG) - (mx (base + sNumH) + 1)) + 1 := by omega
    rw [hsub, Nat.mul_add, Nat.mul_one]
    have hdg : P.deltaGap = P.beta - P.betaScan := rfl
    have := P.hBeta
    omega
  have hk_drop := Nat.mul_le_mul_left P.kFlip hphi_drop
  rw [Nat.mul_add] at hk_drop
  have hk_ge := (kFlip_mul_deltaGap_ge P).1
  have hsc_le := Nat.mul_le_mul_left P.cSc (Nat.add_le_add hscL_sum hscR_sum)
  have hov_le : P.cOv * (my (base + sOvLLen) + my (base + sOvRLen)) ≤
      P.cOv * (mx (base + sOvLLen) + mx (base + sOvRLen)) + 2 * P.cOv := by
    calc P.cOv * (my (base + sOvLLen) + my (base + sOvRLen))
        ≤ P.cOv * (mx (base + sOvLLen) + mx (base + sOvRLen) + 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = P.cOv * (mx (base + sOvLLen) + mx (base + sOvRLen)) + 2 * P.cOv := by ring
  unfold memPotMaint
  rw [hscLL, hscRL]
  omega

private theorem potMaint_removeFromH {P : Params} {base u v : ℕ} {mx my : ℕ → ℕ}
    (hu : u < P.nL) (hv : v < P.nR)
    (hnumG : my (base + sNumG) = mx (base + sNumG))
    (hnumH : my (base + sNumH) = mx (base + sNumH) - 1)
    (hnumH_pos : 1 ≤ mx (base + sNumH)) (hnumH_le_g : mx (base + sNumH) ≤ mx (base + sNumG))
    (hdu_pos : 1 ≤ mx (aDegHL P base + u)) (hdv_pos : 1 ≤ mx (aDegHR P base + v))
    (hdu : my (aDegHL P base + u) = mx (aDegHL P base + u) - 1)
    (hdv : my (aDegHR P base + v) = mx (aDegHR P base + v) - 1)
    (hdLo : ∀ u' < P.nL, u' ≠ u → my (aDegHL P base + u') = mx (aDegHL P base + u'))
    (hdRo : ∀ v' < P.nR, v' ≠ v → my (aDegHR P base + v') = mx (aDegHR P base + v'))
    (hscL : ∀ u' < P.nL, my (aScanDegL P base + u') = mx (aScanDegL P base + u'))
    (hscR : ∀ v' < P.nR, my (aScanDegR P base + v') = mx (aScanDegR P base + v'))
    (_hscL_ge : mx (aDegHL P base + u) ≤ mx (aScanDegL P base + u))
    (_hscR_ge : mx (aDegHR P base + v) ≤ mx (aScanDegR P base + v))
    (hovL : my (base + sOvLLen) = mx (base + sOvLLen))
    (hovR : my (base + sOvRLen) = mx (base + sOvRLen))
    (hscLL : my (base + sScLLen) ≤ mx (base + sScLLen) + 1)
    (hscRL : my (base + sScRLen) ≤ mx (base + sScRLen) + 1) :
    (P.beta < mx (aDegHL P base + u) + mx (aDegHR P base + v) →
      320 + memPotMaint P base my ≤ memPotMaint P base mx) ∧
    (memPotMaint P base my ≤ memPotMaint P base mx +
      P.kFlip * (P.beta + P.betaScan) + 2 * P.cSc + 160) := by
  have hsumL_sq := sum_deg_sq_dec hu hdu_pos hdu hdLo
  have hsumR_sq := sum_deg_sq_dec hv hdv_pos hdv hdRo
  have hscL_sum := sum_scan_diff_dec hu hdu hdLo hscL
  have hscR_sum := sum_scan_diff_dec hv hdv hdRo hscR
  have hsc_inc : P.cSc * ((∑ u' : Fin P.nL,
    (my (aScanDegL P base + u'.val) - my (aDegHL P base + u'.val))) +
        (∑ v' : Fin P.nR, (my (aScanDegR P base + v'.val) - my (aDegHR P base + v'.val)))) ≤
      P.cSc * ((∑ u' : Fin P.nL, (mx (aScanDegL P base + u'.val) - mx (aDegHL P base + u'.val))) +
        (∑ v' : Fin P.nR,
          (mx (aScanDegR P base + v'.val) - mx (aDegHR P base + v'.val)))) + 2 * P.cSc := by
    calc P.cSc * ((∑ u' : Fin P.nL,
      (my (aScanDegL P base + u'.val) - my (aDegHL P base + u'.val))) +
          (∑ v' : Fin P.nR, (my (aScanDegR P base + v'.val) - my (aDegHR P base + v'.val))))
        ≤ P.cSc * (((∑ u' : Fin P.nL,
          (mx (aScanDegL P base + u'.val) - mx (aDegHL P base + u'.val))) +
          (∑ v' : Fin P.nR, (mx (aScanDegR P base + v'.val) - mx (aDegHR P base + v'.val)))) + 2) :=
            Nat.mul_le_mul_left _ (by omega)
      _ = P.cSc * ((∑ u' : Fin P.nL,
        (mx (aScanDegL P base + u'.val) - mx (aDegHL P base + u'.val))) +
          (∑ v' : Fin P.nR,
            (mx (aScanDegR P base + v'.val) - mx (aDegHR P base + v'.val)))) + 2 * P.cSc := by
            ring
  have hq_inc : 80 * (my (base + sScLLen) + my (base + sScRLen)) ≤
      80 * (mx (base + sScLLen) + mx (base + sScRLen)) + 160 := by omega
  have hsub : mx (base + sNumG) - (mx (base + sNumH) - 1) =
      (mx (base + sNumG) - mx (base + sNumH)) + 1 := by omega
  constructor
  · intro hsum_gt
    have hphi_drop : ((P.beta + P.betaScan) * (my (base + sNumG) - my (base + sNumH)) +
        (∑ u' : Fin P.nL, (my (aDegHL P base + u'.val)) ^ 2) +
        (∑ v' : Fin P.nR, (my (aDegHR P base + v'.val)) ^ 2)) + P.deltaGap ≤
        (P.beta + P.betaScan) * (mx (base + sNumG) - mx (base + sNumH)) +
        (∑ u' : Fin P.nL, (mx (aDegHL P base + u'.val)) ^ 2) +
        (∑ v' : Fin P.nR, (mx (aDegHR P base + v'.val)) ^ 2) := by
      rw [hnumG, hnumH, hsub, Nat.mul_add, Nat.mul_one]
      have hdg : P.deltaGap = P.beta - P.betaScan := rfl
      have := P.hBeta
      omega
    have hk_drop := Nat.mul_le_mul_left P.kFlip hphi_drop
    rw [Nat.mul_add] at hk_drop
    have hk_ge := (kFlip_mul_deltaGap_ge P).2
    unfold memPotMaint
    rw [hovL, hovR]
    omega
  · have hphi_le : (P.beta + P.betaScan) * (my (base + sNumG) - my (base + sNumH)) +
        (∑ u' : Fin P.nL, (my (aDegHL P base + u'.val)) ^ 2) +
        (∑ v' : Fin P.nR, (my (aDegHR P base + v'.val)) ^ 2) ≤
        (P.beta + P.betaScan) * (mx (base + sNumG) - mx (base + sNumH)) +
        (∑ u' : Fin P.nL, (mx (aDegHL P base + u'.val)) ^ 2) +
        (∑ v' : Fin P.nR, (mx (aDegHR P base + v'.val)) ^ 2) + (P.beta + P.betaScan) := by
      rw [hnumG, hnumH, hsub, Nat.mul_add, Nat.mul_one]
      omega
    have hk_le := Nat.mul_le_mul_left P.kFlip hphi_le
    rw [Nat.mul_add P.kFlip _ (P.beta + P.betaScan)] at hk_le
    unfold memPotMaint
    rw [hovL, hovR]
    omega

private theorem right_region_frame_of_stacks {P : Params} {base u v : ℕ} {m6 m7 my : ℕ → ℕ}
    (isOv : Bool) (hu_lt : u < P.nL) (hv_lt : v < P.nR)
    (hfy7 : ∀ a, a ≠ base + (if isOv then sOvRLen else sScRLen) →
      a ≠ (if isOv then aInOvR P base else aInScR P base) + v →
      (a < (if isOv then aOvStackR P base else aScStackR P base) ∨
        (if isOv then aInOvR P base else aInScR P base) ≤ a) → my a = m7 a)
    (hf76 : ∀ a, a ≠ base + (if isOv then sOvLLen else sScLLen) →
      a ≠ (if isOv then aInOvL P base else aInScL P base) + u →
      (a < (if isOv then aOvStackL P base else aScStackL P base) ∨
        (if isOv then aInOvL P base else aInScL P base) ≤ a) → m7 a = m6 a) :
    ∀ a, (base + sActRCnt = a ∨ (aPosHR P base ≤ a ∧ a < aInM P base) ∨
      (aDegHR P base ≤ a ∧ a < aMatchR P base) ∨ (aAdjHR P base ≤ a ∧ a < aHK P base)) →
        my a = m6 a := by
  intro a ha
  cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfy7 hf76 <;>
    exact (hfy7 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
      (hf76 a (by wram_omega) (by wram_omega) (by wram_omega))

private theorem addToH_region_frame {P : Params} {base u v : ℕ} {m5 m6 m7 my mx : ℕ → ℕ}
    (hu_lt : u < P.nL) (hv_lt : v < P.nR)
    (hfy7 : ∀ a, a ≠ base + sOvRLen → a ≠ aInOvR P base + v →
      (a < aOvStackR P base ∨ aInOvR P base ≤ a) → my a = m7 a)
    (hf76 : ∀ a, a ≠ base + sOvLLen → a ≠ aInOvL P base + u →
      (a < aOvStackL P base ∨ aInOvL P base ≤ a) → m7 a = m6 a)
    (hf65 : ∀ a, a ≠ base + sActRCnt → (a < aPosHR P base ∨ aPosHR P base + P.maxEdges ≤ a) →
      (a < aDegHR P base ∨ aMatchR P base ≤ a) →
      (a < aAdjHR P base ∨ aHK P base ≤ a) → m6 a = m5 a)
    (hfm_ov6 : ∀ a, (base + sOvLLen = a ∨ base + sOvRLen = a ∨ base + sScLLen = a ∨
      base + sScRLen = a ∨ (aOvStackL P base ≤ a ∧ a < aRightBase P base) ∨
      (aOvStackR P base ≤ a ∧ a < aAdjHL P base)) → m6 a = mx a) :
    (∀ a, (base + sActLCnt = a ∨ (aPosHL P base ≤ a ∧ a < aPosHR P base) ∨
      (aDegHL P base ≤ a ∧ a < aMatchL P base) ∨ (aAdjHL P base ≤ a ∧ a < aAdjHR P base)) →
        my a = m5 a) ∧
    (∀ a, (base + sActRCnt = a ∨ (aPosHR P base ≤ a ∧ a < aInM P base) ∨
      (aDegHR P base ≤ a ∧ a < aMatchR P base) ∨ (aAdjHR P base ≤ a ∧ a < aHK P base)) →
        my a = m6 a) ∧
    (∀ a, (base + sScLLen = a ∨ (aScStackL P base ≤ a ∧ a < aRightBase P base)) → my a = mx a) ∧
    (∀ a, (base + sScRLen = a ∨ (aScStackR P base ≤ a ∧ a < aAdjHL P base)) → my a = mx a) :=
  ⟨fun a ha =>
    (hfy7 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
      ((hf76 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (hf65 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega))),
   right_region_frame_of_stacks true hu_lt hv_lt hfy7 hf76,
   fun a ha =>
    (hfy7 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
      ((hf76 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (hfm_ov6 a (by wram_omega))),
   fun a ha =>
    (hfy7 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
      ((hf76 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (hfm_ov6 a (by wram_omega)))⟩

private theorem removeFromH_region_frame {P : Params} {h u v base : ℕ} {m5 m6 m7 my mx : ℕ → ℕ}
    (hh_lt : h < P.maxEdges) (hu_lt : u < P.nL) (hv_lt : v < P.nR)
    (hfy7 : ∀ a, a ≠ base + sScRLen → a ≠ aInScR P base + v →
      (a < aScStackR P base ∨ aInScR P base ≤ a) → my a = m7 a)
    (hf76 : ∀ a, a ≠ base + sScLLen → a ≠ aInScL P base + u →
      (a < aScStackL P base ∨ aInScL P base ≤ a) → m7 a = m6 a)
    (hf65 : ∀ a, a ≠ base + sActRCnt → a ≠ aDegHR P base + v →
      (a < aPosHR P base ∨ aInM P base ≤ a) → (a < aAdjHR P base ∨ aHK P base ≤ a) →
      (a < aActR P base ∨ aMatchR P base ≤ a) → m6 a = m5 a)
    (hfm_to5 : ∀ a, a ≠ base + sActLCnt → a ≠ aDegHL P base + u →
      (a < aPosHL P base ∨ aPosHR P base ≤ a) → (a < aAdjHL P base ∨ aAdjHR P base ≤ a) →
      (a < aActL P base ∨ aMatchL P base ≤ a) → a ≠ aInH P base + h → a ≠ base + sNumH →
      m5 a = mx a) :
    (∀ a, (base + sActLCnt = a ∨ (aPosHL P base ≤ a ∧ a < aPosHR P base) ∨
      (aDegHL P base ≤ a ∧ a < aMatchL P base) ∨ (aAdjHL P base ≤ a ∧ a < aAdjHR P base)) →
        my a = m5 a) ∧
    (∀ a, (base + sActRCnt = a ∨ (aPosHR P base ≤ a ∧ a < aInM P base) ∨
      (aDegHR P base ≤ a ∧ a < aMatchR P base) ∨ (aAdjHR P base ≤ a ∧ a < aHK P base)) →
        my a = m6 a) ∧
    (∀ a, (base + sOvLLen = a ∨ base + sOvRLen = a ∨
      (aOvStackL P base ≤ a ∧ a < aScStackL P base) ∨
      (aOvStackR P base ≤ a ∧ a < aScStackR P base)) → my a = mx a) :=
  ⟨fun a ha =>
    (hfy7 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
      ((hf76 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (hf65 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega))),
   right_region_frame_of_stacks false hu_lt hv_lt hfy7 hf76,
   fun a ha =>
    (hfy7 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
      ((hf76 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
        ((hf65 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
          (by wram_omega)).trans
          (hfm_to5 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
            (by wram_omega) (by wram_omega) (by wram_omega))))⟩

private theorem edcs_adj_disj (isLeft : Bool) {P : Params} {base : ℕ} {m : ℕ → ℕ}
    (hhdr : HdrInv P base m) :
    let degPtr := if isLeft then pDegHL else pDegHR
    let posPtr := if isLeft then pPosHL else pPosHR
    let adjPtr := if isLeft then pAdjHL else pAdjHR
    let actPtr := if isLeft then pActL else pActR
    let actPosPtr := if isLeft then pActLPos else pActRPos
    let scanPtr := if isLeft then pScanDegL else pScanDegR
    let actCntSlot := if isLeft then sActLCnt else sActRCnt
    let cap := if isLeft then P.nL else P.nR
    let dB := if isLeft then aDegHL P base else aDegHR P base
    let pB := if isLeft then aPosHL P base else aPosHR P base
    let adjB := if isLeft then aAdjHL P base else aAdjHR P base
    let aB := if isLeft then aActL P base else aActR P base
    let apB := if isLeft then aActLPos P base else aActRPos P base
    let scB := if isLeft then aScanDegL P base else aScanDegR P base
    (m (base + degPtr) = dB ∧ m (base + posPtr) = pB ∧ m (base + adjPtr) = adjB ∧
      m (base + actPtr) = aB ∧ m (base + actPosPtr) = apB ∧ m (base + scanPtr) = scB) ∧
    (∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, scanPtr, actCntSlot} : Finset ℕ) →
      (∀ u' < cap, base + s ≠ dB + u' ∧ base + s ≠ aB + u' ∧
        base + s ≠ apB + u' ∧ base + s ≠ scB + u') ∧
      (∀ k < P.maxEdges, base + s ≠ pB + k) ∧
      (∀ t < cap * P.betaScan, base + s ≠ adjB + t)) ∧
    (∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, scanPtr} : Finset ℕ) →
      base + actCntSlot ≠ base + s) ∧
    ((∀ u' < cap, ∀ k < P.maxEdges, dB + u' ≠ pB + k ∧ aB + u' ≠ pB + k ∧
        apB + u' ≠ pB + k ∧ scB + u' ≠ pB + k) ∧
      (∀ u' < cap, ∀ t < cap * P.betaScan, dB + u' ≠ adjB + t ∧ aB + u' ≠ adjB + t ∧
        apB + u' ≠ adjB + t ∧ scB + u' ≠ adjB + t) ∧
      (∀ k < P.maxEdges, ∀ t < cap * P.betaScan, pB + k ≠ adjB + t) ∧
      (∀ u1 < cap, ∀ u2 < cap, dB + u1 ≠ aB + u2 ∧ dB + u1 ≠ apB + u2 ∧ dB + u1 ≠ scB + u2 ∧
        aB + u1 ≠ apB + u2 ∧ aB + u1 ≠ scB + u2 ∧ apB + u1 ≠ scB + u2)) := by
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨⟨hhdr.ptr_eq (by decide) (by decide) rfl, hhdr.ptr_eq (by decide) (by decide) rfl,
        hhdr.ptr_eq (by decide) (by decide) rfl, hhdr.ptr_eq (by decide) (by decide) rfl,
        hhdr.ptr_eq (by decide) (by decide) rfl, hhdr.ptr_eq (by decide) (by decide) rfl⟩,
      fun s hs' =>
        have hs_le : s ≤ 57 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
          wram_omega
        ⟨fun u' hu' => ⟨by wram_omega, by wram_omega, by wram_omega, by wram_omega⟩,
         fun k hk => by wram_omega, fun t ht => by wram_omega⟩,
      fun s hs' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
        wram_omega,
      fun u' hu' k hk => ⟨by wram_omega, by wram_omega, by wram_omega, by wram_omega⟩,
      fun u' hu' t ht => ⟨by wram_omega, by wram_omega, by wram_omega, by wram_omega⟩,
      fun k hk t ht => by wram_omega,
      fun u1 hu1 u2 hu2 =>
        ⟨by wram_omega, by wram_omega, by wram_omega, by wram_omega, by wram_omega, by wram_omega⟩⟩

private theorem edcs_sub_from_steps {P : Params} {base h val : ℕ} {mx m5 m6 my : ℕ → ℕ}
    (hs : SubgraphInv P base mx) (hh_lt : h < P.maxEdges)
    (hinH_y : ∀ k < P.maxEdges, my (aInH P base + k) =
      Function.update (fun k => mx (aInH P base + k)) h val k)
    (hval_bool : val = 0 ∨ val = 1)
    (hval_alive : val = 1 → mx (aAlive P base + h) = 1)
    (hnumH_card : my (base + sNumH) =
      (Finset.univ.filter fun k : Fin P.maxEdges => my (aInH P base + k.val) = 1).card)
    (hmfy : MaintFrame P base mx my)
    (hL_y5 : ∀ a, (base + sActLCnt = a ∨ (aPosHL P base ≤ a ∧ a < aPosHR P base) ∨
      (aDegHL P base ≤ a ∧ a < aMatchL P base) ∨ (aAdjHL P base ≤ a ∧ a < aAdjHR P base)) →
        my a = m5 a)
    (hR_y6 : ∀ a, (base + sActRCnt = a ∨ (aPosHR P base ≤ a ∧ a < aInM P base) ∨
      (aDegHR P base ≤ a ∧ a < aMatchR P base) ∨ (aAdjHR P base ≤ a ∧ a < aHK P base)) →
        my a = m6 a)
    (hadjL5 : AdjSideInv P.nL P.maxEdges P.betaScan (fun t => m5 (aAdjHL P base + t))
      (fun k => m5 (aPosHL P base + k)) (fun u' => m5 (aDegHL P base + u'))
      (fun u' => m5 (aScanDegL P base + u')) (fun k => mx (aUEnd P base + k))
      (Function.update (fun k => mx (aInH P base + k)) h val))
    (hadjR6 : AdjSideInv P.nR P.maxEdges P.betaScan (fun t => m6 (aAdjHR P base + t))
      (fun k => m6 (aPosHR P base + k)) (fun v' => m6 (aDegHR P base + v'))
      (fun v' => m6 (aScanDegR P base + v')) (fun k => mx (aVEnd P base + k))
      (Function.update (fun k => mx (aInH P base + k)) h val))
    (hactL5 : ActInv P.nL (m5 (base + sActLCnt)) (fun i => m5 (aActL P base + i))
      (fun u' => m5 (aActLPos P base + u')) (fun u' => m5 (aDegHL P base + u')))
    (hactR6 : ActInv P.nR (m6 (base + sActRCnt)) (fun i => m6 (aActR P base + i))
      (fun v' => m6 (aActRPos P base + v')) (fun v' => m6 (aDegHR P base + v')))
    (hoL : StackInv P.nL (my (base + sOvLLen)) (fun i => my (aOvStackL P base + i)) (fun u' =>
      my (aInOvL P base + u')))
    (hoR : StackInv P.nR (my (base + sOvRLen)) (fun i => my (aOvStackR P base + i)) (fun v' =>
      my (aInOvR P base + v')))
    (hsL : StackInv P.nL (my (base + sScLLen)) (fun i => my (aScStackL P base + i)) (fun u' =>
      my (aInScL P base + u')))
    (hsR : StackInv P.nR (my (base + sScRLen)) (fun i => my (aScStackR P base + i)) (fun v' =>
      my (aInScR P base + v'))) :
    SubgraphInv P base my := SubgraphInv.of_parts
  (fun k => by
    rw [hinH_y k.val k.isLt]
    by_cases hkh : k.val = h <;> simp [hkh, hval_bool, hs.inH_bool k])
  (fun k hk => by
    rw [hinH_y k.val k.isLt] at hk
    have := k.isLt
    rw [hmfy _ (by wram_omega)]
    by_cases hkh : k.val = h
    · rw [hkh]
      simp only [hkh, Function.update_self] at hk
      exact hval_alive hk
    · simp only [Function.update_of_ne hkh] at hk
      exact hs.inH_alive k hk)
  hnumH_card
  (hadjL5.of_eq (fun t ht => hL_y5 _ (by wram_omega)) (fun k hk => hL_y5 _ (by wram_omega))
    (fun u' hu' => hL_y5 _ (by wram_omega)) (fun u' hu' => hL_y5 _ (by wram_omega))
    (fun k hk => hmfy _ (by wram_omega)) hinH_y)
  (hadjR6.of_eq (fun t ht => hR_y6 _ (by wram_omega)) (fun k hk => hR_y6 _ (by wram_omega))
    (fun v' hv' => hR_y6 _ (by wram_omega)) (fun v' hv' => hR_y6 _ (by wram_omega))
    (fun k hk => hmfy _ (by wram_omega)) hinH_y)
  (hactL5.of_eq (hL_y5 _ (Or.inl rfl)) (fun i hi => hL_y5 _ (by wram_omega))
    (fun u' hu' => hL_y5 _ (by wram_omega)) (fun u' hu' => hL_y5 _ (by wram_omega)))
  (hactR6.of_eq (hR_y6 _ (Or.inl rfl)) (fun i hi => hR_y6 _ (by wram_omega))
    (fun v' hv' => hR_y6 _ (by wram_omega)) (fun v' hv' => hR_y6 _ (by wram_omega)))
  hoL hoR hsL hsR

private theorem edcs_workStack_disj (P : Params) (base : ℕ) :
    (((∀ a b, a < P.nL → b < P.nL → aOvStackL P base + a ≠ aInOvL P base + b) ∧
      (∀ a < P.nL, base + sOvLLen ≠ aOvStackL P base + a ∧ base + sOvLLen ≠ aInOvL P base + a) ∧
      (∀ a < P.nL, base + pInOvL ≠ aInOvL P base + a ∧ base + pOvStackL ≠ aInOvL P base + a ∧
        base + pInOvL ≠ aOvStackL P base + a ∧ base + pOvStackL ≠ aOvStackL P base + a ∧
        base + sOvLLen ≠ base + pInOvL ∧ base + sOvLLen ≠ base + pOvStackL)) ∧
     ((∀ a b, a < P.nR → b < P.nR → aOvStackR P base + a ≠ aInOvR P base + b) ∧
      (∀ a < P.nR, base + sOvRLen ≠ aOvStackR P base + a ∧ base + sOvRLen ≠ aInOvR P base + a) ∧
      (∀ a < P.nR, base + pInOvR ≠ aInOvR P base + a ∧ base + pOvStackR ≠ aInOvR P base + a ∧
        base + pInOvR ≠ aOvStackR P base + a ∧ base + pOvStackR ≠ aOvStackR P base + a ∧
        base + sOvRLen ≠ base + pInOvR ∧ base + sOvRLen ≠ base + pOvStackR))) ∧
    (((∀ a b, a < P.nL → b < P.nL → aScStackL P base + a ≠ aInScL P base + b) ∧
      (∀ a < P.nL, base + sScLLen ≠ aScStackL P base + a ∧ base + sScLLen ≠ aInScL P base + a) ∧
      (∀ a < P.nL, base + pInScL ≠ aInScL P base + a ∧ base + pScStackL ≠ aInScL P base + a ∧
        base + pInScL ≠ aScStackL P base + a ∧ base + pScStackL ≠ aScStackL P base + a ∧
        base + sScLLen ≠ base + pInScL ∧ base + sScLLen ≠ base + pScStackL)) ∧
     ((∀ a b, a < P.nR → b < P.nR → aScStackR P base + a ≠ aInScR P base + b) ∧
      (∀ a < P.nR, base + sScRLen ≠ aScStackR P base + a ∧ base + sScRLen ≠ aInScR P base + a) ∧
      (∀ a < P.nR, base + pInScR ≠ aInScR P base + a ∧ base + pScStackR ≠ aInScR P base + a ∧
        base + pInScR ≠ aScStackR P base + a ∧ base + pScStackR ≠ aScStackR P base + a ∧
        base + sScRLen ≠ base + pInScR ∧ base + sScRLen ≠ base + pScStackR))) := by
  have mk : ∀ {cap lenSlot flagPtr stackPtr sB fB : ℕ},
      lenSlot < 64 → flagPtr < 64 → stackPtr < 64 → lenSlot ≠ flagPtr → lenSlot ≠ stackPtr →
      base + 64 ≤ sB → sB + cap ≤ fB →
      (∀ a b, a < cap → b < cap → sB + a ≠ fB + b) ∧
      (∀ a < cap, base + lenSlot ≠ sB + a ∧ base + lenSlot ≠ fB + a) ∧
      (∀ a < cap, base + flagPtr ≠ fB + a ∧ base + stackPtr ≠ fB + a ∧
        base + flagPtr ≠ sB + a ∧ base + stackPtr ≠ sB + a ∧
        base + lenSlot ≠ base + flagPtr ∧ base + lenSlot ≠ base + stackPtr) :=
    fun h1 h2 h3 h4 h5 h6 h7 =>
      ⟨fun _ _ _ _ => by omega, fun _ _ => ⟨by omega, by omega⟩,
       fun _ _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  exact ⟨⟨mk (by decide) (by decide) (by decide) (by decide) (by decide)
      (by wram_omega) (by wram_omega),
    mk (by decide) (by decide) (by decide) (by decide) (by decide)
      (by wram_omega) (by wram_omega)⟩,
   ⟨mk (by decide) (by decide) (by decide) (by decide) (by decide)
      (by wram_omega) (by wram_omega),
    mk (by decide) (by decide) (by decide) (by decide) (by decide)
      (by wram_omega) (by wram_omega)⟩⟩

private theorem exec_updateInH_numH_step {P : Params} {w base h : ℕ} (isAdd : Bool)
    (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hh_reg : x.regs rH = h) (hhdr : HdrInv P base x.mem) (hh_lt : h < P.maxEdges)
    (hnumH_fit : Fits w (if isAdd then x.mem (base + sNumH) + 1 else x.mem (base + sNumH) - 1)) :
    ∃ x4 : Data 48,
      (∀ {cTail : Code .standard 48} {y : Data 48} {T : ℕ}, ExecWithin w cTail x4 y T →
        ExecWithin w
          (.seq (storeArr pInH rH (if isAdd then rOne else rZero))
            (.seq (loadHdr rVal sNumH)
              (.seq (if isAdd then ram[ rVal ← rVal + rOne ] else ram[ rVal ← rVal - rOne ])
                (.seq (storeHdr sNumH rVal) cTail)))) x y (12 + T)) ∧
      x4.regs rBase = base ∧
      MaintFrame P base x.mem x4.mem ∧
      HdrInv P base x4.mem ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → x4.regs i = x.regs i) ∧
      x4.mem (aInH P base + h) = (if isAdd then 1 else 0) ∧
      x4.mem (base + sNumH) =
        (if isAdd then x.mem (base + sNumH) + 1 else x.mem (base + sNumH) - 1) ∧
      (∀ a, a ≠ aInH P base + h → a ≠ base + sNumH → x4.mem a = x.mem a) ∧
      (∀ a, a ≠ base + sNumH →
        x4.mem a = if a = aInH P base + h then (if isAdd then 1 else 0) else x.mem a) ∧
      (∀ a, aPosHL P base ≤ a → x4.mem a = x.mem a) := by
  have hpinH : x.mem (base + pInH) = aInH P base := hhdr.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x1, e1, b1, rr1, minH1, fm1⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := pInH) (idxVal := h) (val := if isAdd then 1 else 0) (idx := rH)
    (src := if isAdd then rOne else rZero) (by decide) (by cases isAdd <;> decide)
    hb hh_reg (by cases isAdd <;> simpa) (fits_hdr hw (by decide)) (hpinH.symm ▸ by wram_omega)
  rw [hpinH] at minH1 fm1
  have hmf1 : MaintFrame P base x.mem x1.mem := fun a ha => fm1 a (by wram_omega)
  obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sNumH) (dst := rVal) (by decide) b1 (fits_hdr hw (by decide))
  rw [fm1 _ (by wram_omega)] at rv2
  have h1_2 : x2.regs rOne = 1 :=
    (rr2 rOne (by decide) (by decide)).trans ((rr1 rOne (by decide)).trans h1)
  let newNum := if isAdd then x.mem (base + sNumH) + 1 else x.mem (base + sNumH) - 1
  have e3 : ExecWithin w
      (if isAdd then ram[ rVal ← rVal + rOne ] else ram[ rVal ← rVal - rOne ]) x2
      (x2.set rVal newNum) 1 := by
    cases isAdd <;> simp only [newNum, Bool.false_eq_true, ↓reduceIte] at hnumH_fit ⊢
    · exact exec_subOne_step rv2 h1_2 hnumH_fit
    · exact exec_addOne_step rv2 h1_2 hnumH_fit
  obtain ⟨x4, e4, rr4, mnum4, fm4⟩ := exec_storeHdr_step (w := w) (base := base)
    (slot := sNumH) (val := newNum) (src := rVal)
    (x := x2.set rVal newNum) (by decide) (by wram_simp [b2]) (by wram_simp)
    (fits_hdr hw (by decide))
  have b4 : x4.regs rBase = base := (rr4 rBase (by decide)).trans (by wram_simp [b2])
  have hmf4 : MaintFrame P base x.mem x4.mem :=
    hmf1.trans fun a ha => (fm4 a (by wram_omega)).trans (congrFun m2 a)
  have hrr4 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → x4.regs i = x.regs i := fun i h1' h2' => by
    rw [rr4 i h1']
    dsimp only [Data.set]
    rw [Function.update_of_ne h2']
    exact (rr2 i h1' h2').trans (rr1 i h1')
  have hfm14 : ∀ a, a ≠ aInH P base + h → a ≠ base + sNumH → x4.mem a = x.mem a :=
    fun a ha1 ha2 => (fm4 a ha2).trans ((congrFun m2 a).trans (fm1 a ha1))
  have hfm4_ite : ∀ a, a ≠ base + sNumH →
      x4.mem a = if a = aInH P base + h then (if isAdd then 1 else 0) else x.mem a := by
    intro a ha
    rw [fm4 a ha]
    dsimp only [Data.set_mem]
    rw [congrFun m2 a]
    by_cases h' : a = aInH P base + h
    · subst h'
      simp [minH1]
    · simp [h', fm1 a h']
  exact ⟨x4, fun htail => (e1.seq (e2.seq (e3.seq (e4.seq htail)))).mono (by omega),
    b4, hmf4, hmf4.hdr hhdr, hrr4, by simpa using hfm4_ite (aInH P base + h) (by wram_omega),
    mnum4, hfm14, hfm4_ite, fun a _ => hfm14 a (by wram_omega) (by wram_omega)⟩

/-- Execution certificate for `addToHCode`: inserts alive non-`H` edge `h = (u, v)` into `H`,
pushes `u` and `v` onto the overfull stacks in `≤ 200` `Basis.standard` steps while preserving
`MaintFrame` and `SubgraphInv`, and drops `memPotMaint` by at least `320` whenever
`degH(u) + degH(v) < P.betaScan`. -/
theorem exec_addToHCode {P : Params} {w base h u v : ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hh_reg : x.regs rH = h) (hu_reg : x.regs rU = u) (hv_reg : x.regs rV = v)
    (hbs_reg : x.regs rBetaScan = P.betaScan)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hh_lt : h < P.maxEdges) (hal : x.mem (aAlive P base + h) = 1)
    (hin0 : x.mem (aInH P base + h) = 0)
    (hu_eq : x.mem (aUEnd P base + h) = u) (hv_eq : x.mem (aVEnd P base + h) = v)
    (hdu_lt : x.mem (aDegHL P base + u) < P.betaScan)
    (hdv_lt : x.mem (aDegHR P base + v) < P.betaScan) :
    ∃ y : Data 48, ExecWithin w addToHCode x y 200 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      MaintFrame P base x.mem y.mem ∧
      SubgraphInv P base y.mem ∧
      y.mem (aInH P base + h) = 1 ∧
      (∀ k < P.maxEdges, k ≠ h → y.mem (aInH P base + k) = x.mem (aInH P base + k)) ∧
      y.mem (aDegHL P base + u) = x.mem (aDegHL P base + u) + 1 ∧
      y.mem (aDegHR P base + v) = x.mem (aDegHR P base + v) + 1 ∧
      (∀ u' < P.nL, u' ≠ u → y.mem (aDegHL P base + u') = x.mem (aDegHL P base + u')) ∧
      (∀ v' < P.nR, v' ≠ v → y.mem (aDegHR P base + v') = x.mem (aDegHR P base + v')) ∧
      (∀ u' < P.nL, x.mem (aScanDegL P base + u') ≤ y.mem (aScanDegL P base + u') ∧
        y.mem (aScanDegL P base + u') - y.mem (aDegHL P base + u') ≤
          x.mem (aScanDegL P base + u') - x.mem (aDegHL P base + u')) ∧
      (∀ v' < P.nR, x.mem (aScanDegR P base + v') ≤ y.mem (aScanDegR P base + v') ∧
        y.mem (aScanDegR P base + v') - y.mem (aDegHR P base + v') ≤
          x.mem (aScanDegR P base + v') - x.mem (aDegHR P base + v')) ∧
      y.mem (aInOvL P base + u) = 1 ∧ y.mem (aInOvR P base + v) = 1 ∧
      (∀ u' < P.nL, x.mem (aInOvL P base + u') = 1 → y.mem (aInOvL P base + u') = 1) ∧
      (∀ v' < P.nR, x.mem (aInOvR P base + v') = 1 → y.mem (aInOvR P base + v') = 1) ∧
      (∀ u' < P.nL, y.mem (aInScL P base + u') = x.mem (aInScL P base + u')) ∧
      (∀ v' < P.nR, y.mem (aInScR P base + v') = x.mem (aInScR P base + v')) ∧
      (x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v) < P.betaScan →
        320 + memPotMaint P base y.mem ≤ memPotMaint P base x.mem) := by
  have hfk := fits_aHK hw
  have hbeta := P.hBeta
  have hu_lt : u < P.nL := hu_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).1
  have hv_lt : v < P.nR := hv_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).2
  have hnumH_lt : x.mem (base + sNumH) < x.mem (base + sNumG) := by
    rw [hs.numH_eq, hp.numG_eq]
    refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hs.inH_alive k hk
    · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨h, hh_lt⟩, hal⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      omega
  have hnumH_le_m : x.mem (base + sNumH) < P.maxEdges := by
    have hle : x.mem (base + sNumG) ≤ P.maxEdges := by
      rw [hp.numG_eq]
      exact (Finset.card_le_univ _).trans_eq (by simp)
    omega
  -- Steps 1-2: storeArr pInH rH rOne; sNumH ← sNumH + 1
  obtain ⟨x4, he14, b4, hmf4, hhdr4, hrr4, minH4, mnum4, hfm14, _, hfm14_arr⟩ :=
    exec_updateInH_numH_step true hw hb h0 h1 hh_reg hhdr hh_lt (by
      simp only [↓reduceIte]
      wram_omega)
  -- Steps 3-4: adjHAddSideCode Left and Right
  have hadd_side (isLeft : Bool) {s : Data 48} (bs : s.regs rBase = base)
      (hrrs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → s.regs i = x.regs i)
      (hhdrs : HdrInv P base s.mem)
      (hadj_s : AdjSideInv (if isLeft then P.nL else P.nR) P.maxEdges P.betaScan
        (fun t => s.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + t))
        (fun k => s.mem ((if isLeft then aPosHL P base else aPosHR P base) + k))
        (fun u' => s.mem ((if isLeft then aDegHL P base else aDegHR P base) + u'))
        (fun u' => s.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + u'))
        (fun k => x.mem ((if isLeft then aUEnd P base else aVEnd P base) + k))
        (fun k => x.mem (aInH P base + k)))
      (hact_s : ActInv (if isLeft then P.nL else P.nR)
        (s.mem (base + if isLeft then sActLCnt else sActRCnt))
        (fun i => s.mem ((if isLeft then aActL P base else aActR P base) + i))
        (fun u' => s.mem ((if isLeft then aActLPos P base else aActRPos P base) + u'))
        (fun u' => s.mem ((if isLeft then aDegHL P base else aDegHR P base) + u')))
      (hd_lt : s.mem ((if isLeft then aDegHL P base else aDegHR P base) +
        (if isLeft then u else v)) < P.betaScan) :=
    let hdisj := edcs_adj_disj isLeft hhdrs
    exec_adjHAddSideCode (w := w) (v := if isLeft then u else v)
      (vReg := if isLeft then rU else rV)
      (by cases isLeft <;> decide) bs
      ((hrrs rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
      (by
        cases isLeft
        · exact (hrrs rV (by decide) (by decide) (by decide) (by decide)).trans hv_reg
        · exact (hrrs rU (by decide) (by decide) (by decide) (by decide)).trans hu_reg)
      ((hrrs rH (by decide) (by decide) (by decide) (by decide)).trans hh_reg)
      ((hrrs rBetaScan (by decide) (by decide) (by decide) (by decide)).trans hbs_reg)
      (by cases isLeft <;> assumption) hh_lt hd_lt (by cases isLeft <;> assumption) hin0
      hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2 hadj_s hact_s
      (fun t ht => fits_hdr hw (by
        cases isLeft <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at ht <;> wram_omega))
      (by
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact ⟨by wram_omega, by wram_omega, by wram_omega, by wram_omega, by wram_omega,
            by wram_omega, by wram_omega, by wram_omega⟩)
  have hside_frame (isLeft : Bool) {s s' : Data 48}
      (hmfs : MaintFrame P base x.mem s.mem)
      (hslot : (if isLeft then u else v) * P.betaScan +
        s.mem ((if isLeft then aDegHL P base else aDegHR P base) +
          (if isLeft then u else v)) < (if isLeft then P.nL else P.nR) * P.betaScan)
      (fm : ∀ a, a ≠ base + (if isLeft then sActLCnt else sActRCnt) →
        a ≠ (if isLeft then aPosHL P base else aPosHR P base) + h →
        a ≠ (if isLeft then aAdjHL P base else aAdjHR P base) +
          ((if isLeft then u else v) * P.betaScan +
            s.mem ((if isLeft then aDegHL P base else aDegHR P base) +
              (if isLeft then u else v))) →
        a ≠ (if isLeft then aDegHL P base else aDegHR P base) + (if isLeft then u else v) →
        a ≠ (if isLeft then aScanDegL P base else aScanDegR P base) + (if isLeft then u else v) →
        (∀ i < (if isLeft then P.nL else P.nR),
          a ≠ (if isLeft then aActL P base else aActR P base) + i) →
        a ≠ (if isLeft then aActLPos P base else aActRPos P base) + (if isLeft then u else v) →
        s'.mem a = s.mem a) :
      (∀ a, a ≠ base + (if isLeft then sActLCnt else sActRCnt) →
        (a < (if isLeft then aPosHL P base else aPosHR P base) ∨
          (if isLeft then aPosHR P base else aPosHR P base + P.maxEdges) ≤ a) →
        (a < (if isLeft then aDegHL P base else aDegHR P base) ∨
          (if isLeft then aMatchL P base else aMatchR P base) ≤ a) →
        (a < (if isLeft then aAdjHL P base else aAdjHR P base) ∨
          (if isLeft then aAdjHR P base else aHK P base) ≤ a) → s'.mem a = s.mem a) ∧
      MaintFrame P base x.mem s'.mem := by
    have hf : ∀ a, a ≠ base + (if isLeft then sActLCnt else sActRCnt) →
        (a < (if isLeft then aPosHL P base else aPosHR P base) ∨
          (if isLeft then aPosHR P base else aPosHR P base + P.maxEdges) ≤ a) →
        (a < (if isLeft then aDegHL P base else aDegHR P base) ∨
          (if isLeft then aMatchL P base else aMatchR P base) ≤ a) →
        (a < (if isLeft then aAdjHL P base else aAdjHR P base) ∨
          (if isLeft then aAdjHR P base else aHK P base) ≤ a) → s'.mem a = s.mem a := by
      intro a h1' h2' h3' h4'
      cases isLeft <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' h4' hslot fm ⊢ <;>
        exact fm a h1' (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
          (fun _ _ => by wram_omega) (by wram_omega)
    refine ⟨hf, hmfs.trans fun a ha => ?_⟩
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf <;>
      exact hf a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
  have hadjL4 := (hs.adjLeft hp).of_eq (fun _ _ => hfm14_arr _ (by wram_omega))
    (fun _ _ => hfm14_arr _ (by wram_omega)) (fun _ _ => hfm14_arr _ (by wram_omega))
    (fun _ _ => hfm14_arr _ (by wram_omega)) (fun _ _ => rfl) (fun _ _ => rfl)
  have hactL4 := hs.actLeft.of_eq (hfm14 _ (by wram_omega) (by wram_omega))
    (fun _ _ => hfm14_arr _ (by wram_omega)) (fun _ _ => hfm14_arr _ (by wram_omega))
    (fun _ _ => hfm14_arr _ (by wram_omega))
  have hdu4_lt : x4.mem (aDegHL P base + u) < P.betaScan :=
    (hfm14_arr (aDegHL P base + u) (by wram_omega)).symm ▸ hdu_lt
  obtain ⟨x5, e5, b5, rr5, hadjL5, hactL5, hdu5, hscu5, hdL_oth5, fm5⟩ :=
    hadd_side true b4 (fun i h1' h2' _ _ => hrr4 i h1' h2') hhdr4 hadjL4 hactL4 hdu4_lt
  obtain ⟨hf54, hmf5⟩ := hside_frame true hmf4 (by
    simp only [↓reduceIte]
    stride_omega) fm5
  simp only [↓reduceIte] at hdu5 hscu5 hdL_oth5 hf54
  have hhdr5 : HdrInv P base x5.mem := hmf5.hdr hhdr
  have hrr5 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 →
      x5.regs i = x.regs i := fun i h1' h2' h3' h4' =>
    (rr5 i h1' h2' h3' h4').trans (hrr4 i h1' h2')
  clear fm5 hadjL4 hactL4 hdu4_lt hnumH_le_m b4 hrr4 rr5 hhdr4
  have hfm_R5 : ∀ a, (base + sActRCnt = a ∨ (aPosHR P base ≤ a ∧ a < aInM P base) ∨
      (aDegHR P base ≤ a ∧ a < aMatchR P base) ∨ (aAdjHR P base ≤ a ∧ a < aHK P base)) →
      x5.mem a = x.mem a := fun a ha =>
    (hf54 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)).trans
      (hfm14 a (by wram_omega) (by wram_omega))
  have hadjR5 := (hs.adjRight hp).of_eq (fun _ _ => hfm_R5 _ (by wram_omega))
    (fun _ _ => hfm_R5 _ (by wram_omega)) (fun _ _ => hfm_R5 _ (by wram_omega))
    (fun _ _ => hfm_R5 _ (by wram_omega)) (fun _ _ => rfl) (fun _ _ => rfl)
  have hactR5 := hs.actRight.of_eq (hfm_R5 _ (Or.inl rfl))
    (fun _ _ => hfm_R5 _ (by wram_omega)) (fun _ _ => hfm_R5 _ (by wram_omega))
    (fun _ _ => hfm_R5 _ (by wram_omega))
  have hdv5_eq : x5.mem (aDegHR P base + v) = x.mem (aDegHR P base + v) := hfm_R5 _ (by wram_omega)
  have hdv5_lt : x5.mem (aDegHR P base + v) < P.betaScan := hdv5_eq.symm ▸ hdv_lt
  obtain ⟨x6, e6, b6, rr6, hadjR6, hactR6, hdv6, hscv6, hdR_oth6, fm6⟩ :=
    hadd_side false b5 hrr5 hhdr5 hadjR5 hactR5 hdv5_lt
  obtain ⟨hf65, hmf6⟩ := hside_frame false hmf5 (by
    simp only [Bool.false_eq_true, ↓reduceIte]
    stride_omega) fm6
  simp only [Bool.false_eq_true, ↓reduceIte] at hdv6 hscv6 hdR_oth6 hf65
  have hhdr6 : HdrInv P base x6.mem := hmf6.hdr hhdr
  have hrr6 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 →
      x6.regs i = x.regs i := fun i h1' h2' h3' h4' =>
    (rr6 i h1' h2' h3' h4').trans (hrr5 i h1' h2' h3' h4')
  clear hadd_side hside_frame fm6 hadjR5 hactR5 hdv5_lt b5 rr6 hrr5 hhdr5
  have hfm_ov6 : ∀ a, (base + sOvLLen = a ∨ base + sOvRLen = a ∨ base + sScLLen = a ∨
      base + sScRLen = a ∨ (aOvStackL P base ≤ a ∧ a < aRightBase P base) ∨
      (aOvStackR P base ≤ a ∧ a < aAdjHL P base)) → x6.mem a = x.mem a := fun a ha =>
    (hf65 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)).trans
      ((hf54 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (hfm14 a (by wram_omega) (by wram_omega)))
  -- Step 5: pushStackCode Left (ovStackL)
  have _ := hs.ovLLen_le
  have hovL6 := hs.ovLStack.of_eq (hfm_ov6 _ (Or.inl rfl))
    (fun _ _ => hfm_ov6 _ (by wram_omega)) (fun _ _ => hfm_ov6 _ (by wram_omega))
  obtain ⟨x7, e7, b7, rr7, hovL7, hinOvL_u7, hovLLen7, fm7⟩ := exec_pushStackCode (w := w)
    (base := base) (flagPtrSlot := pInOvL) (stackPtrSlot := pOvStackL) (lenSlot := sOvLLen)
    (cap := P.nL) (v := u) (sBase := aOvStackL P base) (fBase := aInOvL P base) (vReg := rU)
    (by decide) b6 ((hrr6 rZero (by decide) (by decide) (by decide) (by decide)).trans h0)
    ((hrr6 rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((hrr6 rU (by decide) (by decide) (by decide) (by decide)).trans hu_reg) hu_lt
    (hhdr6.ptr_eq (by decide) (by decide) rfl) (hhdr6.ptr_eq (by decide) (by decide) rfl)
    (edcs_workStack_disj P base).1.1.1 (edcs_workStack_disj P base).1.1.2.1
    (edcs_workStack_disj P base).1.1.2.2
    hovL6 ⟨fits_hdr hw (by decide), fits_hdr hw (by decide), fits_hdr hw (by decide)⟩
    ⟨by wram_omega, by wram_omega⟩
  have hmf7 : MaintFrame P base x.mem x7.mem := hmf6.trans fun a ha =>
    fm7 a (by wram_omega) (by wram_omega) (fun _ _ => by wram_omega)
  have hhdr7 : HdrInv P base x7.mem := hmf7.hdr hhdr
  have hrr7 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 →
      x7.regs i = x.regs i := fun i h1' h2' h3' h4' =>
    (rr7 i h1' h2').trans (hrr6 i h1' h2' h3' h4')
  have hf76 : ∀ a, a ≠ base + sOvLLen → a ≠ aInOvL P base + u →
      (a < aOvStackL P base ∨ aInOvL P base ≤ a) → x7.mem a = x6.mem a :=
    fun a h1' h2' h3' => fm7 a h1' h2' (fun _ _ => by wram_omega)
  clear hovL6 b6 rr7 hrr6 hhdr6 fm7
  have hf76_out : ∀ a, (a < base + sOvLLen ∨ (base + sOvRLen ≤ a ∧ a < aOvStackL P base) ∨
      aScStackL P base ≤ a) → x7.mem a = x6.mem a := fun a ha =>
    hf76 a (by wram_omega) (by wram_omega) (by wram_omega)
  -- Step 6: pushStackCode Right (ovStackR)
  have hfm_ovR7 : ∀ a, (base + sOvRLen = a ∨
      (aOvStackR P base ≤ a ∧ a < aScStackR P base)) → x7.mem a = x.mem a := fun a ha =>
    (hf76_out a (by wram_omega)).trans (hfm_ov6 a (by wram_omega))
  have _ := hs.ovRLen_le
  have hovR7 := hs.ovRStack.of_eq (hfm_ovR7 _ (Or.inl rfl))
    (fun _ _ => hfm_ovR7 _ (by wram_omega)) (fun _ _ => hfm_ovR7 _ (by wram_omega))
  obtain ⟨y, e8, by_, rry, hovRy, hinOvR_vy, hovRLeny, fmy⟩ := exec_pushStackCode (w := w)
    (base := base) (flagPtrSlot := pInOvR) (stackPtrSlot := pOvStackR) (lenSlot := sOvRLen)
    (cap := P.nR) (v := v) (sBase := aOvStackR P base) (fBase := aInOvR P base) (vReg := rV)
    (by decide) b7 ((hrr7 rZero (by decide) (by decide) (by decide) (by decide)).trans h0)
    ((hrr7 rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((hrr7 rV (by decide) (by decide) (by decide) (by decide)).trans hv_reg) hv_lt
    (hhdr7.ptr_eq (by decide) (by decide) rfl) (hhdr7.ptr_eq (by decide) (by decide) rfl)
    (edcs_workStack_disj P base).1.2.1 (edcs_workStack_disj P base).1.2.2.1
    (edcs_workStack_disj P base).1.2.2.2
    hovR7 ⟨fits_hdr hw (by decide), fits_hdr hw (by decide), fits_hdr hw (by decide)⟩
    ⟨by wram_omega, by wram_omega⟩
  have he_exec : ExecWithin w addToHCode x y 200 :=
    (he14 (e5.seq (e6.seq (e7.seq e8)))).mono (by omega)
  have hmfy : MaintFrame P base x.mem y.mem := hmf7.trans fun a ha =>
    fmy a (by wram_omega) (by wram_omega) (fun _ _ => by wram_omega)
  have hfy7 : ∀ a, a ≠ base + sOvRLen → a ≠ aInOvR P base + v →
      (a < aOvStackR P base ∨ aInOvR P base ≤ a) → y.mem a = x7.mem a :=
    fun a h1' h2' h3' => fmy a h1' h2' (fun _ _ => by wram_omega)
  clear he14 e5 e6 e7 e8 hw hfk hbeta hb h0 h1 hh_reg hu_reg hv_reg hbs_reg hhdr hp
    b7 hovR7 hhdr7 hmf4 hmf5 hmf6 hmf7 fmy hdu_lt hdv_lt hu_eq hv_eq
  have hfy7_out : ∀ a, (a < base + sOvRLen ∨ (base + sScLLen ≤ a ∧ a < aOvStackR P base) ∨
      aScStackR P base ≤ a) → y.mem a = x7.mem a := fun a ha =>
    hfy7 a (by wram_omega) (by wram_omega) (by wram_omega)
  have hy4 : ∀ a, (a = base + sNumH ∨ (aInH P base ≤ a ∧ a < aPosHL P base)) →
      y.mem a = x4.mem a := fun a ha =>
    (hfy7_out a (by wram_omega)).trans ((hf76_out a (by wram_omega)).trans
      ((hf65 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (hf54 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega))))
  have hinH_y : ∀ k < P.maxEdges, y.mem (aInH P base + k) =
      Function.update (fun k => x.mem (aInH P base + k)) h 1 k := by
    intro k hk
    rw [hy4 _ (by wram_omega)]
    by_cases hkh : k = h
    · subst hkh
      simp only [Function.update_self]
      exact minH4
    · simp only [Function.update_of_ne hkh]
      exact hfm14 _ (by omega) (by wram_omega)
  have hnumH_y : y.mem (base + sNumH) = x.mem (base + sNumH) + 1 :=
    (hy4 _ (Or.inl rfl)).trans mnum4
  have hnumH_card : y.mem (base + sNumH) =
      (Finset.univ.filter fun k : Fin P.maxEdges => y.mem (aInH P base + k.val) = 1).card := by
    rw [hnumH_y, hs.numH_eq]
    have hset : (Finset.univ.filter fun k : Fin P.maxEdges => y.mem (aInH P base + k.val) = 1) =
        insert ⟨h, hh_lt⟩ (Finset.univ.filter fun k : Fin P.maxEdges =>
          x.mem (aInH P base + k.val) = 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, hinH_y k.val k.isLt]
      by_cases hkh : k.val = h <;> simp [hkh]
    rw [hset, Finset.card_insert_of_notMem (by simp [hin0])]
  obtain ⟨hL_y5, hR_y6, hscL_eq, hscR_eq⟩ := addToH_region_frame hu_lt hv_lt hfy7 hf76 hf65 hfm_ov6
  have _ := hovL7.len_le
  have _ := hs.scLLen_le
  have _ := hs.scRLen_le
  have hsub_y : SubgraphInv P base y.mem := edcs_sub_from_steps hs hh_lt hinH_y (Or.inr rfl)
    (fun _ => hal) hnumH_card hmfy hL_y5 hR_y6 hadjL5 hadjR6 hactL5 hactR6
    (hovL7.of_eq (hfy7_out _ (by wram_omega))
      (fun _ _ => hfy7_out _ (by wram_omega)) (fun _ _ => hfy7_out _ (by wram_omega)))
    hovRy
    (hs.scLStack.of_eq (hscL_eq _ (Or.inl rfl))
      (fun _ _ => hscL_eq _ (by wram_omega)) (fun _ _ => hscL_eq _ (by wram_omega)))
    (hs.scRStack.of_eq (hscR_eq _ (Or.inl rfl))
      (fun _ _ => hscR_eq _ (by wram_omega)) (fun _ _ => hscR_eq _ (by wram_omega)))
  clear hadjL5 hadjR6 hactL5 hactR6 hovL7 hovRy hnumH_card hf54 hf65 hfm14 mnum4 minH4 hy4 hal hin0
  -- Degree, scanDeg, and stack summaries
  have hdegL_y5 : ∀ u' < P.nL, y.mem (aDegHL P base + u') = x5.mem (aDegHL P base + u') :=
    fun _ _ => hL_y5 _ (by wram_omega)
  have hscanL_y5 : ∀ u' < P.nL, y.mem (aScanDegL P base + u') = x5.mem (aScanDegL P base + u') :=
    fun _ _ => hL_y5 _ (by wram_omega)
  have hdegR_y6 : ∀ v' < P.nR, y.mem (aDegHR P base + v') = x6.mem (aDegHR P base + v') :=
    fun _ _ => hR_y6 _ (by wram_omega)
  have hscanR_y6 : ∀ v' < P.nR, y.mem (aScanDegR P base + v') = x6.mem (aScanDegR P base + v') :=
    fun _ _ => hR_y6 _ (by wram_omega)
  have hdegL_4 : ∀ u' < P.nL, x4.mem (aDegHL P base + u') = x.mem (aDegHL P base + u') :=
    fun _ _ => hfm14_arr _ (by wram_omega)
  have hscanL_4 : ∀ u' < P.nL, x4.mem (aScanDegL P base + u') = x.mem (aScanDegL P base + u') :=
    fun _ _ => hfm14_arr _ (by wram_omega)
  have hscanR_5 : ∀ v' < P.nR, x5.mem (aScanDegR P base + v') = x.mem (aScanDegR P base + v') :=
    fun _ _ => hfm_R5 _ (by wram_omega)
  have hdegR_5 : ∀ v' < P.nR, x5.mem (aDegHR P base + v') = x.mem (aDegHR P base + v') :=
    fun _ _ => hfm_R5 _ (by wram_omega)
  have hdu_y : y.mem (aDegHL P base + u) = x.mem (aDegHL P base + u) + 1 := by
    rw [hdegL_y5 u hu_lt, hdu5, hdegL_4 u hu_lt]
  have hdv_y : y.mem (aDegHR P base + v) = x.mem (aDegHR P base + v) + 1 := by
    rw [hdegR_y6 v hv_lt, hdv6, hdv5_eq]
  have hdL_oth_y : ∀ u' < P.nL, u' ≠ u → y.mem (aDegHL P base + u') = x.mem (aDegHL P base + u') :=
    fun u' hu' hne => by rw [hdegL_y5 u' hu', (hdL_oth5 u' hu' hne).1, hdegL_4 u' hu']
  have hdR_oth_y : ∀ v' < P.nR, v' ≠ v → y.mem (aDegHR P base + v') = x.mem (aDegHR P base + v') :=
    fun v' hv' hne => by rw [hdegR_y6 v' hv', (hdR_oth6 v' hv' hne).1, hdegR_5 v' hv']
  have hsc_y {cap v0 dB scB : ℕ}
      (hge : x.mem (dB + v0) ≤ x.mem (scB + v0))
      (hd0 : y.mem (dB + v0) = x.mem (dB + v0) + 1)
      (hsc0 : y.mem (scB + v0) = max (x.mem (scB + v0)) (x.mem (dB + v0) + 1))
      (hoth : ∀ w' < cap, w' ≠ v0 →
        y.mem (dB + w') = x.mem (dB + w') ∧ y.mem (scB + w') = x.mem (scB + w')) :
      ∀ w' < cap, x.mem (scB + w') ≤ y.mem (scB + w') ∧
        y.mem (scB + w') - y.mem (dB + w') ≤ x.mem (scB + w') - x.mem (dB + w') := by
    intro w' hw'
    by_cases heq : w' = v0
    · subst heq
      omega
    · obtain ⟨h1', h2'⟩ := hoth w' hw' heq
      rw [h1', h2']
      exact ⟨le_refl _, le_refl _⟩
  have hscL_y := hsc_y (cap := P.nL) (v0 := u) (dB := aDegHL P base) (scB := aScanDegL P base)
    (hs.scanDegL_ge ⟨u, hu_lt⟩) hdu_y
    (by rw [hscanL_y5 u hu_lt, hscu5, hscanL_4 u hu_lt, hdegL_4 u hu_lt])
    (fun u' hu' hne => ⟨hdL_oth_y u' hu' hne, by
      rw [hscanL_y5 u' hu', (hdL_oth5 u' hu' hne).2, hscanL_4 u' hu']⟩)
  have hscR_y := hsc_y (cap := P.nR) (v0 := v) (dB := aDegHR P base) (scB := aScanDegR P base)
    (hs.scanDegR_ge ⟨v, hv_lt⟩) hdv_y
    (by rw [hscanR_y6 v hv_lt, hscv6, hdv5_eq, hscanR_5 v hv_lt])
    (fun v' hv' hne => ⟨hdR_oth_y v' hv' hne, by
      rw [hscanR_y6 v' hv', (hdR_oth6 v' hv' hne).2, hscanR_5 v' hv']⟩)
  have hinOvL_y : ∀ u' < P.nL, x.mem (aInOvL P base + u') = 1 → y.mem (aInOvL P base + u') = 1 := by
    intro u' hu' h1'
    by_cases heq : u' = u
    · subst heq
      exact (hfy7_out _ (by wram_omega)).trans hinOvL_u7
    · rw [hfy7_out _ (by wram_omega), hf76 _ (by wram_omega) (by omega) (by wram_omega),
        hfm_ov6 _ (by wram_omega)]
      exact h1'
  have hinOvR_y : ∀ v' < P.nR, x.mem (aInOvR P base + v') = 1 → y.mem (aInOvR P base + v') = 1 := by
    intro v' hv' h1'
    by_cases heq : v' = v
    · subst heq
      exact hinOvR_vy
    · rw [hfy7 _ (by wram_omega) (by omega) (by wram_omega),
        hf76_out _ (by wram_omega), hfm_ov6 _ (by wram_omega)]
      exact h1'
  have hinScL_y : ∀ u' < P.nL, y.mem (aInScL P base + u') = x.mem (aInScL P base + u') :=
    fun _ _ => hscL_eq _ (by wram_omega)
  have hinScR_y : ∀ v' < P.nR, y.mem (aInScR P base + v') = x.mem (aInScR P base + v') :=
    fun _ _ => hscR_eq _ (by wram_omega)
  refine ⟨y, he_exec, by_, fun i h1' h2' h3' h4' => (rry i h1' h2').trans (hrr7 i h1' h2' h3' h4'),
    hmfy, hsub_y, by simp [hinH_y h hh_lt], fun k hk hne => by simp [hinH_y k hk, hne],
    hdu_y, hdv_y, hdL_oth_y, hdR_oth_y, hscL_y, hscR_y,
    (hfy7_out _ (by wram_omega)).trans hinOvL_u7, hinOvR_vy,
    hinOvL_y, hinOvR_y, hinScL_y, hinScR_y, ?_⟩
  -- Potential drop when degHL[u] + degHR[v] < betaScan
  intro hsum_lt
  exact potMaint_addToH hu_lt hv_lt (hmfy _ (by wram_omega)) hnumH_y hnumH_lt
    hdu_y hdv_y hdL_oth_y hdR_oth_y (fun u' hu' => (hscL_y u' hu').2)
    (fun v' hv' => (hscR_y v' hv').2)
    (by
      rw [hfy7_out _ (by wram_omega)]
      rwa [hfm_ov6 _ (Or.inl rfl)] at hovLLen7)
    (by rwa [hfm_ovR7 _ (Or.inl rfl)] at hovRLeny)
    (hscL_eq _ (Or.inl rfl)) (hscR_eq _ (Or.inl rfl)) hsum_lt

/-- Pop top element from a `StackInv` stack into `dst` and clear its membership flag (`18` insts).
-/
private def popStackCode (flagPtr stackPtr lenSlot : ℕ) (dst : Fin 48) : Code .standard 48 :=
  .seq (loadHdr rVal lenSlot)
    (.seq (ram[ rVal ← rVal - rOne ])
      (.seq (storeHdr lenSlot rVal)
        (.seq (loadArr dst stackPtr rVal) (storeArr flagPtr dst rZero))))

private theorem exec_popStackCode {w base flagPtr stackPtr lenSlot cap sB fB : ℕ} {dst : Fin 48}
    (hdst : dst ≠ rPtr ∧ dst ≠ rVal ∧ dst ≠ rBase ∧ dst ≠ rZero ∧ dst ≠ rOne)
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hlen_pos : 0 < x.mem (base + lenSlot))
    (hsB : x.mem (base + stackPtr) = sB) (hfB : x.mem (base + flagPtr) = fB)
    (hdisj_sf : ∀ a b, a < cap → b < cap → sB + a ≠ fB + b)
    (hdisj_len : ∀ a < cap, base + lenSlot ≠ sB + a ∧ base + lenSlot ≠ fB + a)
    (hdisj_ptrs : ∀ a < cap, base + flagPtr ≠ sB + a ∧ base + flagPtr ≠ fB + a ∧
      base + lenSlot ≠ base + flagPtr ∧ base + lenSlot ≠ base + stackPtr)
    (hs : StackInv cap (x.mem (base + lenSlot)) (fun i => x.mem (sB + i))
      (fun u => x.mem (fB + u)))
    (hfit_s : Fits w (base + flagPtr) ∧ Fits w (base + stackPtr) ∧ Fits w (base + lenSlot))
    (hfit_a : Fits w (fB + cap) ∧ Fits w (sB + cap)) :
    ∃ y : Data 48, ExecWithin w (popStackCode flagPtr stackPtr lenSlot dst) x y 18 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ dst → y.regs i = x.regs i) ∧
      y.regs dst = x.mem (sB + (x.mem (base + lenSlot) - 1)) ∧
      y.regs dst < cap ∧
      y.mem (base + lenSlot) = x.mem (base + lenSlot) - 1 ∧
      StackInv cap (y.mem (base + lenSlot)) (fun i => y.mem (sB + i))
        (fun u => y.mem (fB + u)) ∧
      y.mem (fB + y.regs dst) = 0 ∧
      (∀ a, a ≠ base + lenSlot → a ≠ fB + y.regs dst → y.mem a = x.mem a) := by
  set len' := x.mem (base + lenSlot) - 1 with hlen'_def
  have hlen'_lt : len' < x.mem (base + lenSlot) := by omega
  have hlen'_cap : len' < cap := lt_of_lt_of_le hlen'_lt hs.len_le
  set v := x.mem (sB + len') with hv_def
  have hv_lt : v < cap := (hs.mem_valid len' hlen'_lt).1
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := lenSlot) (dst := rVal) (by decide) hb hfit_s.2.2
  have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide)).trans h1
  have e2 : ExecWithin w (ram[ rVal ← rVal - rOne ] : Code .standard 48) x1
      (x1.set rVal len') 1 := exec_subOne_step rv1 h1_1 (by fits)
  obtain ⟨x3, e3, rr3, ml3, fm3⟩ := exec_storeHdr_step (w := w) (base := base)
    (slot := lenSlot) (val := len') (src := rVal) (x := x1.set rVal len')
    (by decide) (by wram_simp [b1]) (by wram_simp) hfit_s.2.2
  have b3 : x3.regs rBase = base := (rr3 rBase (by decide)).trans (by wram_simp [b1])
  rw [Data.set_mem, m1] at fm3
  have hps3 : x3.mem (base + stackPtr) = sB :=
    (fm3 _ (hdisj_ptrs v hv_lt).2.2.2.symm).trans hsB
  have hrv3 : x3.regs rVal = len' := (rr3 rVal (by decide)).trans (by wram_simp)
  obtain ⟨x4, e4, m4, b4, rv4, rr4⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := stackPtr) (idxVal := len') (dst := dst) (idx := rVal)
    hdst.2.2.1 (by decide) b3 hrv3 hfit_s.2.1 (hps3.symm ▸ by fits)
  rw [hps3, fm3 _ (hdisj_len len' hlen'_cap).1.symm] at rv4
  have hpf4 : x4.mem (base + flagPtr) = fB :=
    (congrFun m4 _).trans ((fm3 _ (hdisj_ptrs v hv_lt).2.2.1.symm).trans hfB)
  have h0_4 : x4.regs rZero = 0 := by
    rw [rr4 rZero (by decide) hdst.2.2.2.1.symm, rr3 rZero (by decide)]
    dsimp only [Data.set]
    rw [Function.update_of_ne (by decide)]
    exact (rr1 rZero (by decide) (by decide)).trans h0
  obtain ⟨y, e5, by_, rry, mf5, fm5⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := flagPtr) (idxVal := v) (val := 0) (idx := dst) (src := rZero)
    hdst.1 (by decide) b4 rv4 h0_4 hfit_s.1 (hpf4.symm ▸ by fits)
  rw [hpf4] at mf5 fm5
  have hfm : ∀ a, a ≠ base + lenSlot → a ≠ fB + v → y.mem a = x.mem a := fun a h1' h2' =>
    (fm5 a h2').trans ((congrFun m4 a).trans (fm3 a h1'))
  have hlen_y : y.mem (base + lenSlot) = len' :=
    (fm5 _ (hdisj_len v hv_lt).2).trans ((congrFun m4 _).trans ml3)
  have hst_y : StackInv cap (y.mem (base + lenSlot)) (fun i => y.mem (sB + i))
      (fun u => y.mem (fB + u)) := by
    rw [hlen_y]
    have hs_eq : ∀ i < cap, y.mem (sB + i) = x.mem (sB + i) := fun i hi =>
      hfm _ (hdisj_len i hi).1.symm (hdisj_sf i v hi hv_lt)
    exact {
      len_le := by omega
      mem_valid := fun i hi => by
        have hm := hs.mem_valid i (lt_trans hi hlen'_lt)
        have hne : x.mem (sB + i) ≠ v := fun heq =>
          absurd (hs.nodup i len' (lt_trans hi hlen'_lt) hlen'_lt heq) (by omega)
        rw [hs_eq i (lt_of_lt_of_le hi (by omega)), hfm _ (hdisj_len _ hm.1).2.symm (by omega)]
        exact hm
      nodup := fun i j hi hj => by
        rw [hs_eq i (lt_of_lt_of_le hi (by omega)), hs_eq j (lt_of_lt_of_le hj (by omega))]
        exact hs.nodup i j (lt_trans hi hlen'_lt) (lt_trans hj hlen'_lt)
      flag_iff := fun u hu => by
        by_cases huv : u = v
        · subst huv
          rw [mf5]
          exact ⟨Or.inl rfl, ⟨fun hc => by omega, fun ⟨i, hi, heq⟩ => by
            rw [hs_eq i (lt_of_lt_of_le hi (by omega))] at heq
            exact absurd (hs.nodup i len' (lt_trans hi hlen'_lt) hlen'_lt heq) (by omega)⟩⟩
        · rw [hfm _ (hdisj_len u hu).2.symm (by omega)]
          refine ⟨(hs.flag_iff u hu).1, (hs.flag_iff u hu).2.trans ⟨?_, ?_⟩⟩
          · rintro ⟨i, hi, heq⟩
            have hil : i ≠ len' := fun h' => huv (by rw [← heq, h'])
            exact ⟨i, by omega, (hs_eq i (lt_of_lt_of_le hi hs.len_le)).trans heq⟩
          · rintro ⟨i, hi, heq⟩
            rw [hs_eq i (lt_of_lt_of_le hi (by omega))] at heq
            exact ⟨i, lt_trans hi hlen'_lt, heq⟩
    }
  have hdst_y : y.regs dst = v := (rry dst hdst.1).trans rv4
  refine ⟨y, (e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono (by omega), by_,
    fun i h1' h2' h3' => by
      rw [rry i h1', rr4 i h1' h3', rr3 i h1']
      dsimp only [Data.set]
      rw [Function.update_of_ne h2']
      exact rr1 i h1' h2',
    hdst_y, hdst_y.symm ▸ hv_lt, hlen_y, hst_y, hdst_y.symm ▸ mf5,
    fun a h1' h2' => hfm a h1' (hdst_y ▸ h2')⟩

private theorem edcs_rem_sc_frame {P : Params} {base h u v : ℕ} {mx m5 m6 : ℕ → ℕ}
    (hh_lt : h < P.maxEdges) (hu_lt : u < P.nL) (hv_lt : v < P.nR)
    (hf65 : ∀ a, a ≠ base + sActRCnt → a ≠ aDegHR P base + v →
      (a < aPosHR P base ∨ aInM P base ≤ a) → (a < aAdjHR P base ∨ aHK P base ≤ a) →
      (a < aActR P base ∨ aMatchR P base ≤ a) → m6 a = m5 a)
    (hfm_to5 : ∀ a, a ≠ base + sActLCnt → a ≠ aDegHL P base + u →
      (a < aPosHL P base ∨ aPosHR P base ≤ a) → (a < aAdjHL P base ∨ aAdjHR P base ≤ a) →
      (a < aActL P base ∨ aMatchL P base ≤ a) → a ≠ aInH P base + h → a ≠ base + sNumH →
      m5 a = mx a) :
    m6 (base + sScLLen) = mx (base + sScLLen) ∧ m6 (base + sScRLen) = mx (base + sScRLen) ∧
    (∀ i < P.nL, m6 (aScStackL P base + i) = mx (aScStackL P base + i)) ∧
    (∀ u' < P.nL, m6 (aInScL P base + u') = mx (aInScL P base + u')) ∧
    (∀ i < P.nR, m6 (aScStackR P base + i) = mx (aScStackR P base + i)) ∧
    (∀ v' < P.nR, m6 (aInScR P base + v') = mx (aInScR P base + v')) ∧
    m6 (aScanDegL P base + u) = mx (aScanDegL P base + u) ∧
    m6 (aScanDegR P base + v) = mx (aScanDegR P base + v) := by
  have hstep : ∀ a, (a = base + sScLLen ∨ a = base + sScRLen ∨
      (aScStackL P base ≤ a ∧ a < aRightBase P base) ∨
      (aScStackR P base ≤ a ∧ a < aAdjHL P base) ∨
      a = aScanDegL P base + u ∨ a = aScanDegR P base + v) → m6 a = mx a := fun a ha =>
    (hf65 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)).trans
      (hfm_to5 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
        (by wram_omega) (by wram_omega))
  exact ⟨hstep _ (by wram_omega), hstep _ (by wram_omega),
    fun _ _ => hstep _ (by wram_omega), fun _ _ => hstep _ (by wram_omega),
    fun _ _ => hstep _ (by wram_omega), fun _ _ => hstep _ (by wram_omega),
    hstep _ (by wram_omega), hstep _ (by wram_omega)⟩

private theorem edcs_rem_inH_numH {P : Params} {base h u v : ℕ} {mx m2 m4 m5 m6 m7 my : ℕ → ℕ}
    (hh_lt : h < P.maxEdges) (hu_lt : u < P.nL) (hv_lt : v < P.nR)
    (hs : SubgraphInv P base mx) (hin1 : mx (aInH P base + h) = 1)
    (hfy7 : ∀ a, a ≠ base + sScRLen → a ≠ aInScR P base + v →
      (a < aScStackR P base ∨ aInScR P base ≤ a) → my a = m7 a)
    (hf76 : ∀ a, a ≠ base + sScLLen → a ≠ aInScL P base + u →
      (a < aScStackL P base ∨ aInScL P base ≤ a) → m7 a = m6 a)
    (hf65 : ∀ a, a ≠ base + sActRCnt → a ≠ aDegHR P base + v →
      (a < aPosHR P base ∨ aInM P base ≤ a) → (a < aAdjHR P base ∨ aHK P base ≤ a) →
      (a < aActR P base ∨ aMatchR P base ≤ a) → m6 a = m5 a)
    (fm5 : ∀ a, a ≠ base + sActLCnt → a ≠ aDegHL P base + u →
      (∀ k < P.maxEdges, a ≠ aPosHL P base + k) → (∀ t < P.nL * P.betaScan, a ≠ aAdjHL P base + t) →
      (∀ i < P.nL, a ≠ aActL P base + i) → (∀ u' < P.nL, a ≠ aActLPos P base + u') → m5 a = m4 a)
    (fm4 : ∀ a, a ≠ base + sNumH → m4 a = m2 a)
    (m2 : m2 = fun a => if a = aInH P base + h then 0 else mx a)
    (mnum4 : m4 (base + sNumH) = mx (base + sNumH) - 1) :
    (∀ k < P.maxEdges,
      my (aInH P base + k) = Function.update (fun k => mx (aInH P base + k)) h 0 k) ∧
    my (base + sNumH) = mx (base + sNumH) - 1 ∧
    my (base + sNumH) = (Finset.univ.filter fun k : Fin P.maxEdges =>
      my (aInH P base + k.val) = 1).card := by
  have hkeep4 : ∀ a, (a = base + sNumH ∨ (aInH P base ≤ a ∧ a < aInH P base + P.maxEdges)) →
      my a = m4 a := fun a ha =>
    (hfy7 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
      ((hf76 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
        ((hf65 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
          (by wram_omega)).trans
          (fm5 a (by wram_omega) (by wram_omega) (fun _ _ => by wram_omega)
            (fun _ _ => by wram_omega) (fun _ _ => by wram_omega) (fun _ _ => by wram_omega))))
  have hinH_y : ∀ k < P.maxEdges, my (aInH P base + k) =
      Function.update (fun k => mx (aInH P base + k)) h 0 k := fun k hk => by
    rw [hkeep4 _ (by wram_omega), fm4 _ (by wram_omega), m2]
    by_cases hkh : k = h <;> simp [hkh]
  have hnumH_y : my (base + sNumH) = mx (base + sNumH) - 1 :=
    (hkeep4 _ (Or.inl rfl)).trans mnum4
  refine ⟨hinH_y, hnumH_y, ?_⟩
  rw [hnumH_y, hs.numH_eq]
  have hset : (Finset.univ.filter fun k : Fin P.maxEdges => my (aInH P base + k.val) = 1) =
      (Finset.univ.filter fun k : Fin P.maxEdges => mx (aInH P base + k.val) = 1).erase ⟨h,
        hh_lt⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      ne_eq, Fin.ext_iff, hinH_y k.val k.isLt]
    by_cases hkh : k.val = h <;> simp [hkh]
  rw [hset, Finset.card_erase_of_mem (by simp [hin1])]

private theorem exec_removeFromH_step14 {P : Params} {w base h u v : ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hh_reg : x.regs rH = h) (hu_reg : x.regs rU = u) (hv_reg : x.regs rV = v)
    (hbs_reg : x.regs rBetaScan = P.betaScan)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hh_lt : h < P.maxEdges) (hin1 : x.mem (aInH P base + h) = 1)
    (hu_eq : x.mem (aUEnd P base + h) = u) (hv_eq : x.mem (aVEnd P base + h) = v) :
    ∃ x4 x5 x6 : Data 48,
      (∀ (cTail : Code .standard 48) (y : Data 48) (T : ℕ), ExecWithin w cTail x6 y T →
        ExecWithin w (.seq (storeArr pInH rH rZero)
          (.seq (loadHdr rVal sNumH) (.seq (ram[ rVal ← rVal - rOne ])
            (.seq (storeHdr sNumH rVal)
              (.seq (adjHRemSideCode pDegHL pPosHL pAdjHL pActL pActLPos sActLCnt rU)
                (.seq (adjHRemSideCode pDegHR pPosHR pAdjHR pActR pActRPos sActRCnt rV) cTail))))))
          x y (170 + T)) ∧
      x6.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
        i ≠ rTmp1 → x6.regs i = x.regs i) ∧
      MaintFrame P base x.mem x6.mem ∧
      AdjSideInv P.nL P.maxEdges P.betaScan (fun t => x5.mem (aAdjHL P base + t))
        (fun k => x5.mem (aPosHL P base + k)) (fun u' => x5.mem (aDegHL P base + u'))
        (fun u' => x5.mem (aScanDegL P base + u')) (fun k => x.mem (aUEnd P base + k))
        (Function.update (fun k => x.mem (aInH P base + k)) h 0) ∧
      ActInv P.nL (x5.mem (base + sActLCnt)) (fun i => x5.mem (aActL P base + i))
        (fun u' => x5.mem (aActLPos P base + u')) (fun u' => x5.mem (aDegHL P base + u')) ∧
      AdjSideInv P.nR P.maxEdges P.betaScan (fun t => x6.mem (aAdjHR P base + t))
        (fun k => x6.mem (aPosHR P base + k)) (fun v' => x6.mem (aDegHR P base + v'))
        (fun v' => x6.mem (aScanDegR P base + v')) (fun k => x.mem (aVEnd P base + k))
        (Function.update (fun k => x.mem (aInH P base + k)) h 0) ∧
      ActInv P.nR (x6.mem (base + sActRCnt)) (fun i => x6.mem (aActR P base + i))
        (fun v' => x6.mem (aActRPos P base + v')) (fun v' => x6.mem (aDegHR P base + v')) ∧
      1 ≤ x4.mem (aDegHL P base + u) ∧ x5.mem (aDegHL P base + u) = x4.mem (aDegHL P base + u) - 1 ∧
      (∀ u' < P.nL, u' ≠ u → x5.mem (aDegHL P base + u') = x4.mem (aDegHL P base + u')) ∧
      (∀ q < x4.mem (aPosHL P base + h),
        x5.mem (aAdjHL P base + (u * P.betaScan + q))
          = x4.mem (aAdjHL P base + (u * P.betaScan + q))) ∧
      1 ≤ x5.mem (aDegHR P base + v) ∧ x6.mem (aDegHR P base + v) = x5.mem (aDegHR P base + v) - 1 ∧
      (∀ v' < P.nR, v' ≠ v → x6.mem (aDegHR P base + v') = x5.mem (aDegHR P base + v')) ∧
      (∀ q < x5.mem (aPosHR P base + h),
        x6.mem (aAdjHR P base + (v * P.betaScan + q))
          = x5.mem (aAdjHR P base + (v * P.betaScan + q))) ∧
      x4.mem (base + sNumH) = x.mem (base + sNumH) - 1 ∧
      (∀ a, a ≠ aInH P base + h → a ≠ base + sNumH → x4.mem a = x.mem a) ∧
      (∀ a, a ≠ base + sNumH → x4.mem a = if a = aInH P base + h then 0 else x.mem a) ∧
      (∀ a, a ≠ base + sActLCnt → a ≠ aDegHL P base + u →
        (∀ k < P.maxEdges, a ≠ aPosHL P base + k) →
        (∀ t < P.nL * P.betaScan, a ≠ aAdjHL P base + t) →
        (∀ i < P.nL, a ≠ aActL P base + i) →
        (∀ u' < P.nL, a ≠ aActLPos P base + u') → x5.mem a = x4.mem a) ∧
      (∀ a, a ≠ base + sActLCnt → a ≠ aDegHL P base + u →
        (a < aPosHL P base ∨ aPosHR P base ≤ a) → (a < aAdjHL P base ∨ aAdjHR P base ≤ a) →
        (a < aActL P base ∨ aMatchL P base ≤ a) → a ≠ aInH P base + h → a ≠ base + sNumH →
        x5.mem a = x.mem a) ∧
      (∀ a, a ≠ base + sActRCnt → a ≠ aDegHR P base + v →
        (a < aPosHR P base ∨ aInM P base ≤ a) → (a < aAdjHR P base ∨ aHK P base ≤ a) →
        (a < aActR P base ∨ aMatchR P base ≤ a) → x6.mem a = x5.mem a) := by
  have hfk := fits_aHK hw
  have hbeta := P.hBeta
  have hal := hs.inH_alive ⟨h, hh_lt⟩ hin1
  have hu_lt : u < P.nL := hu_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).1
  have hv_lt : v < P.nR := hv_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).2
  have hnumH_le_m : x.mem (base + sNumH) ≤ P.maxEdges := by
    rw [hs.numH_eq]
    exact (Finset.card_le_univ _).trans_eq (by simp)
  -- Steps 1-2: inH[h] ← 0; sNumH ← sNumH - 1
  obtain ⟨x4, he14, b4, hmf4, hhdr4, hrr4, _, mnum4, hfm14, hfm4_ite, hfm14_arr⟩ :=
    exec_updateInH_numH_step false hw hb h0 h1 hh_reg hhdr hh_lt (by
      simp only [Bool.false_eq_true, ↓reduceIte]
      wram_omega)
  -- Steps 3-4: adjHRemSideCode Left and Right
  have hrem_side (isLeft : Bool) {s : Data 48} (bs : s.regs rBase = base)
      (hrrs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
        i ≠ rTmp1 → s.regs i = x.regs i)
      (hhdrs : HdrInv P base s.mem)
      (hadj_s : AdjSideInv (if isLeft then P.nL else P.nR) P.maxEdges P.betaScan
        (fun t => s.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + t))
        (fun k => s.mem ((if isLeft then aPosHL P base else aPosHR P base) + k))
        (fun u' => s.mem ((if isLeft then aDegHL P base else aDegHR P base) + u'))
        (fun u' => s.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + u'))
        (fun k => x.mem ((if isLeft then aUEnd P base else aVEnd P base) + k))
        (fun k => x.mem (aInH P base + k)))
      (hact_s : ActInv (if isLeft then P.nL else P.nR)
        (s.mem (base + if isLeft then sActLCnt else sActRCnt))
        (fun i => s.mem ((if isLeft then aActL P base else aActR P base) + i))
        (fun u' => s.mem ((if isLeft then aActLPos P base else aActRPos P base) + u'))
        (fun u' => s.mem ((if isLeft then aDegHL P base else aDegHR P base) + u'))) :=
    let hdisj := edcs_adj_disj isLeft hhdrs
    exec_adjHRemSideCode (w := w) (v := if isLeft then u else v)
      (vReg := if isLeft then rU else rV)
      (by cases isLeft <;> decide) bs
      ((hrrs rZero (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans h0)
      ((hrrs rOne (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans h1)
      (by
        cases isLeft
        · exact (hrrs rV (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hv_reg
        · exact (hrrs rU (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hu_reg)
      ((hrrs rH (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hh_reg)
      ((hrrs rBetaScan (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hbs_reg)
      (by cases isLeft <;> assumption) hh_lt (by cases isLeft <;> assumption) hin1
      ⟨hdisj.1.1, hdisj.1.2.1, hdisj.1.2.2.1, hdisj.1.2.2.2.1, hdisj.1.2.2.2.2.1⟩
      (fun t ht => hdisj.2.1 t (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        tauto))
      (fun t ht => hdisj.2.2.1 t (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        tauto))
      hdisj.2.2.2 hadj_s hact_s
      (fun t ht => fits_hdr hw (by
        cases isLeft <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at ht <;> wram_omega))
      (by
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact ⟨by wram_omega, by wram_omega, by wram_omega, by wram_omega, by wram_omega,
            by wram_omega, by wram_omega⟩)
  have hadjL4 := (hs.adjLeft hp).of_eq (fun _ _ => hfm14_arr _ (by wram_omega))
    (fun _ _ => hfm14_arr _ (by wram_omega)) (fun _ _ => hfm14_arr _ (by wram_omega))
    (fun _ _ => hfm14_arr _ (by wram_omega)) (fun _ _ => rfl) (fun _ _ => rfl)
  have hactL4 := hs.actLeft.of_eq (hfm14 _ (by wram_omega) (by wram_omega))
    (fun _ _ => hfm14_arr _ (by wram_omega)) (fun _ _ => hfm14_arr _ (by wram_omega))
    (fun _ _ => hfm14_arr _ (by wram_omega))
  obtain ⟨x5, e5, b5, rr5, hadjL5, hactL5, hdu_pos5, hdu5, hdL_oth5, hadjL_pre5, fm5⟩ :=
    hrem_side true b4 (fun i h1' h2' _ _ _ _ => hrr4 i h1' h2') hhdr4 hadjL4 hactL4
  simp only [↓reduceIte] at hdu_pos5 hdu5 hdL_oth5 hadjL_pre5 fm5
  have hmf5 : MaintFrame P base x.mem x5.mem := hmf4.trans fun a ha =>
    fm5 a (by wram_omega) (by wram_omega) (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)
      (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)
  have hhdr5 : HdrInv P base x5.mem := hmf5.hdr hhdr
  have hrr5 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
      i ≠ rTmp1 → x5.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' =>
    (rr5 i h1' h2' h3' h4' h5' h6').trans (hrr4 i h1' h2')
  have hfm_to5 : ∀ a, a ≠ base + sActLCnt → a ≠ aDegHL P base + u →
      (a < aPosHL P base ∨ aPosHR P base ≤ a) → (a < aAdjHL P base ∨ aAdjHR P base ≤ a) →
      (a < aActL P base ∨ aMatchL P base ≤ a) → a ≠ aInH P base + h → a ≠ base + sNumH →
      x5.mem a = x.mem a := fun a h1' h2' h3' h4' h5' h6' h7' =>
    (fm5 a h1' h2' (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)
      (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)).trans (hfm14 a h6' h7')
  have hfm_R5 : ∀ a, (base + sActRCnt = a ∨ (aPosHR P base ≤ a ∧ a < aInM P base) ∨
      (aDegHR P base ≤ a ∧ a < aMatchR P base) ∨ (aAdjHR P base ≤ a ∧ a < aHK P base)) →
      x5.mem a = x.mem a := fun a ha =>
    hfm_to5 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
      (by wram_omega) (by wram_omega) (by wram_omega)
  have hadjR5 := (hs.adjRight hp).of_eq (fun _ _ => hfm_R5 _ (by wram_omega))
    (fun _ _ => hfm_R5 _ (by wram_omega)) (fun _ _ => hfm_R5 _ (by wram_omega))
    (fun _ _ => hfm_R5 _ (by wram_omega)) (fun _ _ => rfl) (fun _ _ => rfl)
  have hactR5 := hs.actRight.of_eq (hfm_R5 _ (Or.inl rfl))
    (fun _ _ => hfm_R5 _ (by wram_omega)) (fun _ _ => hfm_R5 _ (by wram_omega))
    (fun _ _ => hfm_R5 _ (by wram_omega))
  obtain ⟨x6, e6, b6, rr6, hadjR6, hactR6, hdv_pos6, hdv6, hdR_oth6, hadjR_pre6, fm6⟩ :=
    hrem_side false b5 hrr5 hhdr5 hadjR5 hactR5
  simp only [Bool.false_eq_true, ↓reduceIte] at hdv_pos6 hdv6 hdR_oth6 hadjR_pre6 fm6
  have hmf6 : MaintFrame P base x.mem x6.mem := hmf5.trans fun a ha =>
    fm6 a (by wram_omega) (by wram_omega) (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)
      (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)
  have hrr6 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
      i ≠ rTmp1 → x6.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' =>
    (rr6 i h1' h2' h3' h4' h5' h6').trans (hrr5 i h1' h2' h3' h4' h5' h6')
  have hf65 : ∀ a, a ≠ base + sActRCnt → a ≠ aDegHR P base + v →
      (a < aPosHR P base ∨ aInM P base ≤ a) → (a < aAdjHR P base ∨ aHK P base ≤ a) →
      (a < aActR P base ∨ aMatchR P base ≤ a) → x6.mem a = x5.mem a :=
    fun a h1' h2' h3' h4' h5' => fm6 a h1' h2'
      (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)
      (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)
  exact ⟨x4, x5, x6, fun cTail y T htail => (he14 (e5.seq (e6.seq htail))).mono (by omega),
    b6, hrr6, hmf6, hadjL5, hactL5, hadjR6, hactR6, hdu_pos5, hdu5, hdL_oth5, hadjL_pre5,
    hdv_pos6, hdv6, hdR_oth6, hadjR_pre6, mnum4, hfm14, hfm4_ite, fm5, hfm_to5, hf65⟩

/-- Execution certificate for `removeFromHCode`: removes alive `H`-edge `h = (u, v)` from `H`,
conditionally queues `u` and `v` onto the lazy-scan stacks in `≤ 255` `Basis.standard` steps while
preserving `MaintFrame` and `SubgraphInv`, drops `memPotMaint` by at least `320` whenever
`degH(u) + degH(v) > P.beta`, and otherwise increases `memPotMaint` by at most
`P.kFlip * (P.beta + P.betaScan) + 2 * P.cSc + 160`. -/
theorem exec_removeFromHCode {P : Params} {w base h u v : ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hh_reg : x.regs rH = h) (hu_reg : x.regs rU = u) (hv_reg : x.regs rV = v)
    (hbs_reg : x.regs rBetaScan = P.betaScan) (hg_reg : x.regs rGamma = P.gamma)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hh_lt : h < P.maxEdges) (hin1 : x.mem (aInH P base + h) = 1)
    (hu_eq : x.mem (aUEnd P base + h) = u) (hv_eq : x.mem (aVEnd P base + h) = v) :
    ∃ y : Data 48, ExecWithin w removeFromHCode x y 255 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
        i ≠ rTmp1 → y.regs i = x.regs i) ∧
      MaintFrame P base x.mem y.mem ∧
      SubgraphInv P base y.mem ∧
      y.mem (aInH P base + h) = 0 ∧
      (∀ k < P.maxEdges, k ≠ h → y.mem (aInH P base + k) = x.mem (aInH P base + k)) ∧
      1 ≤ x.mem (aDegHL P base + u) ∧ 1 ≤ x.mem (aDegHR P base + v) ∧
      y.mem (aDegHL P base + u) = x.mem (aDegHL P base + u) - 1 ∧
      y.mem (aDegHR P base + v) = x.mem (aDegHR P base + v) - 1 ∧
      (∀ u' < P.nL, u' ≠ u → y.mem (aDegHL P base + u') = x.mem (aDegHL P base + u')) ∧
      (∀ v' < P.nR, v' ≠ v → y.mem (aDegHR P base + v') = x.mem (aDegHR P base + v')) ∧
      (∀ u' < P.nL, y.mem (aScanDegL P base + u') = x.mem (aScanDegL P base + u')) ∧
      (∀ v' < P.nR, y.mem (aScanDegR P base + v') = x.mem (aScanDegR P base + v')) ∧
      (∀ u' < P.nL, y.mem (aInOvL P base + u') = x.mem (aInOvL P base + u')) ∧
      (∀ v' < P.nR, y.mem (aInOvR P base + v') = x.mem (aInOvR P base + v')) ∧
      (P.gamma < y.mem (aScanDegL P base + u) - y.mem (aDegHL P base + u) →
        y.mem (aInScL P base + u) = 1) ∧
      (P.gamma < y.mem (aScanDegR P base + v) - y.mem (aDegHR P base + v) →
        y.mem (aInScR P base + v) = 1) ∧
      (∀ u' < P.nL, x.mem (aInScL P base + u') = 1 → y.mem (aInScL P base + u') = 1) ∧
      (∀ v' < P.nR, x.mem (aInScR P base + v') = 1 → y.mem (aInScR P base + v') = 1) ∧
      (P.beta < x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v) →
        320 + memPotMaint P base y.mem ≤ memPotMaint P base x.mem) ∧
      (memPotMaint P base y.mem ≤ memPotMaint P base x.mem +
        P.kFlip * (P.beta + P.betaScan) + 2 * P.cSc + 160) ∧
      (y.mem (base + sNumH) = x.mem (base + sNumH) - 1 ∧ 1 ≤ x.mem (base + sNumH)) ∧
      (∀ q < x.mem (aPosHL P base + h),
        y.mem (aAdjHL P base + (u * P.betaScan + q)) =
          x.mem (aAdjHL P base + (u * P.betaScan + q))) ∧
      (∀ q < x.mem (aPosHR P base + h),
        y.mem (aAdjHR P base + (v * P.betaScan + q)) =
          x.mem (aAdjHR P base + (v * P.betaScan + q))) := by
  have hfk := fits_aHK hw
  have hbeta := P.hBeta
  have hal := hs.inH_alive ⟨h, hh_lt⟩ hin1
  have hu_lt : u < P.nL := hu_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).1
  have hv_lt : v < P.nR := hv_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).2
  have hnumH_pos : 1 ≤ x.mem (base + sNumH) := by
    rw [hs.numH_eq]
    exact Finset.card_pos.mpr ⟨⟨h, hh_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin1⟩⟩
  have hnumH_le_g : x.mem (base + sNumH) ≤ x.mem (base + sNumG) := by
    rw [hs.numH_eq, hp.numG_eq]
    exact Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hs.inH_alive k hk
  obtain ⟨x4, x5, x6, e16, b6, hrr6, hmf6, hadjL5, hactL5, hadjR6, hactR6,
    hdu_pos5, hdu5, hdL_oth5, hadjL_pre5, hdv_pos6, hdv6, hdR_oth6, hadjR_pre6,
    mnum4, hfm14, hfm4_ite, fm5, hfm_to5, hf65⟩ :=
    exec_removeFromH_step14 hw hb h0 h1 hh_reg hu_reg hv_reg hbs_reg hhdr hp hs hh_lt hin1 hu_eq
      hv_eq
  have hhdr6 : HdrInv P base x6.mem := hmf6.hdr hhdr
  -- Step 5: maybePushScCode Left
  obtain ⟨h6_scLL, h6_scRL, h6_scSL, h6_inSL, h6_scSR, h6_inSR, h6_scDL, h6_scDR⟩ :=
    edcs_rem_sc_frame hh_lt hu_lt hv_lt hf65 hfm_to5
  have hscL6 := hs.scLStack.of_eq h6_scLL
    (fun i hi => h6_scSL i (lt_of_lt_of_le hi hs.scLLen_le)) h6_inSL
  have hfit_diffL : Fits w (x6.mem (aScanDegL P base + u) - x6.mem (aDegHL P base + u)) := by
    have hle : x.mem (aScanDegL P base + u) ≤ P.betaScan := hs.scanDegL_le ⟨u, hu_lt⟩
    rw [h6_scDL]
    wram_omega
  obtain ⟨x7, e7, b7, rr7, hscL7, hinScL_u7, hinScL_m7, hscLLen7, fm7⟩ :=
    exec_maybePushScCode (w := w) (base := base) (scanPtr := pScanDegL) (degPtr := pDegHL)
      (flagPtr := pInScL) (stackPtr := pScStackL) (lenSlot := sScLLen) (cap := P.nL) (v := u)
      (gamma := P.gamma) (scB := aScanDegL P base) (dB := aDegHL P base) (fB := aInScL P base)
      (sB := aScStackL P base) (vReg := rU) (by decide) b6
      ((hrr6 rZero (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans h0)
      ((hrr6 rOne (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans h1)
      ((hrr6 rU (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hu_reg)
      ((hrr6 rGamma (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hg_reg)
      hu_lt ⟨hhdr6.ptr_eq (by decide) (by decide) rfl, hhdr6.ptr_eq (by decide) (by decide) rfl,
        hhdr6.ptr_eq (by decide) (by decide) rfl, hhdr6.ptr_eq (by decide) (by decide) rfl⟩
      (edcs_workStack_disj P base).2.1.1 (edcs_workStack_disj P base).2.1.2.1
      (edcs_workStack_disj P base).2.1.2.2 hscL6
      ⟨fits_hdr hw (by decide), fits_hdr hw (by decide), fits_hdr hw (by decide),
       fits_hdr hw (by decide), fits_hdr hw (by decide)⟩
      ⟨by wram_omega, by wram_omega, by wram_omega, by wram_omega⟩ hfit_diffL
  have hmf7 : MaintFrame P base x.mem x7.mem := hmf6.trans fun a ha =>
    fm7 a (by wram_omega) (by wram_omega) (fun _ _ => by wram_omega)
  have hhdr7 : HdrInv P base x7.mem := hmf7.hdr hhdr
  have hrr7 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
      i ≠ rTmp1 → x7.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' =>
    (rr7 i h1' h2' h3').trans (hrr6 i h1' h2' h3' h4' h5' h6')
  have hf76 : ∀ a, a ≠ base + sScLLen → a ≠ aInScL P base + u →
      (a < aScStackL P base ∨ aInScL P base ≤ a) → x7.mem a = x6.mem a :=
    fun a h1' h2' h3' => fm7 a h1' h2' (fun _ _ => by wram_omega)
  have hf76_out : ∀ a, (a < base + sScLLen ∨ (base + sScRLen ≤ a ∧ a < aScStackL P base) ∨
      aRightBase P base ≤ a) → x7.mem a = x6.mem a := fun a ha =>
    hf76 a (by wram_omega) (by wram_omega) (by wram_omega)
  -- Step 6: maybePushScCode Right
  have _ := hs.scRLen_le
  have hscR7 := hs.scRStack.of_eq ((hf76_out _ (by wram_omega)).trans h6_scRL)
    (fun i hi => (hf76_out _ (by wram_omega)).trans (h6_scSR i (lt_of_lt_of_le hi hs.scRLen_le)))
    (fun v' hv' => (hf76_out _ (by wram_omega)).trans (h6_inSR v' hv'))
  have hfit_diffR : Fits w (x7.mem (aScanDegR P base + v) - x7.mem (aDegHR P base + v)) := by
    have h1' : x7.mem (aScanDegR P base + v) = x.mem (aScanDegR P base + v) :=
      (hf76_out _ (by wram_omega)).trans h6_scDR
    have hle : x.mem (aScanDegR P base + v) ≤ P.betaScan := hs.scanDegR_le ⟨v, hv_lt⟩
    rw [h1']
    wram_omega
  obtain ⟨y, e8, by_, rry, hscRy, hinScR_vy, hinScR_my, hscRLeny, fmy⟩ :=
    exec_maybePushScCode (w := w) (base := base) (scanPtr := pScanDegR) (degPtr := pDegHR)
      (flagPtr := pInScR) (stackPtr := pScStackR) (lenSlot := sScRLen) (cap := P.nR) (v := v)
      (gamma := P.gamma) (scB := aScanDegR P base) (dB := aDegHR P base) (fB := aInScR P base)
      (sB := aScStackR P base) (vReg := rV) (by decide) b7
      ((hrr7 rZero (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans h0)
      ((hrr7 rOne (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans h1)
      ((hrr7 rV (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hv_reg)
      ((hrr7 rGamma (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hg_reg)
      hv_lt ⟨hhdr7.ptr_eq (by decide) (by decide) rfl, hhdr7.ptr_eq (by decide) (by decide) rfl,
        hhdr7.ptr_eq (by decide) (by decide) rfl, hhdr7.ptr_eq (by decide) (by decide) rfl⟩
      (edcs_workStack_disj P base).2.2.1 (edcs_workStack_disj P base).2.2.2.1
      (edcs_workStack_disj P base).2.2.2.2 hscR7
      ⟨fits_hdr hw (by decide), fits_hdr hw (by decide), fits_hdr hw (by decide),
       fits_hdr hw (by decide), fits_hdr hw (by decide)⟩
      ⟨by wram_omega, by wram_omega, by wram_omega, by wram_omega⟩ hfit_diffR
  have he_exec : ExecWithin w removeFromHCode x y 255 :=
    (e16 _ y _ (e7.seq e8)).mono (by omega)
  have hmfy : MaintFrame P base x.mem y.mem := hmf7.trans fun a ha =>
    fmy a (by wram_omega) (by wram_omega) (fun _ _ => by wram_omega)
  have hfy7 : ∀ a, a ≠ base + sScRLen → a ≠ aInScR P base + v →
      (a < aScStackR P base ∨ aInScR P base ≤ a) → y.mem a = x7.mem a :=
    fun a h1' h2' h3' => fmy a h1' h2' (fun _ _ => by wram_omega)
  clear e16 e7 e8 hw hfk hbeta hb h0 h1 hh_reg hu_reg hv_reg hbs_reg hg_reg hhdr hp
    b6 b7 hrr6 rr7 hfit_diffL hfit_diffR hhdr6 hhdr7 hmf6 hmf7 hscL6 fmy fm7 hal
  have hfy7_out : ∀ a, (a < base + sScRLen ∨ (base + 18 ≤ a ∧ a < aScStackR P base) ∨
      aAdjHL P base ≤ a) → y.mem a = x7.mem a := fun a ha =>
    hfy7 a (by wram_omega) (by wram_omega) (by wram_omega)
  -- Summary equations
  obtain ⟨hinH_y, hnumH_y, hnumH_card⟩ := edcs_rem_inH_numH hh_lt hu_lt hv_lt hs hin1
    hfy7 hf76 hf65 fm5 hfm4_ite rfl mnum4
  obtain ⟨hL_y5, hR_y6, hov_eq⟩ := removeFromH_region_frame hh_lt hu_lt hv_lt hfy7 hf76 hf65 hfm_to5
  have _ := hs.ovLLen_le
  have _ := hs.ovRLen_le
  have _ := hscL7.len_le
  have hsub_y : SubgraphInv P base y.mem := edcs_sub_from_steps hs hh_lt hinH_y (Or.inl rfl)
    (fun hc => by omega) hnumH_card hmfy hL_y5 hR_y6 hadjL5 hadjR6 hactL5 hactR6
    (hs.ovLStack.of_eq (hov_eq _ (Or.inl rfl))
      (fun _ _ => hov_eq _ (by wram_omega)) (fun _ _ => hov_eq _ (by wram_omega)))
    (hs.ovRStack.of_eq (hov_eq _ (Or.inr (Or.inl rfl)))
      (fun _ _ => hov_eq _ (by wram_omega)) (fun _ _ => hov_eq _ (by wram_omega)))
    (hscL7.of_eq (hfy7_out _ (by wram_omega))
      (fun _ _ => hfy7_out _ (by wram_omega)) (fun _ _ => hfy7_out _ (by wram_omega)))
    hscRy
  clear hadjL5 hactL5 hadjR6 hactR6 hscL7 hscRy hnumH_card h6_scSL fm5 hfm4_ite mnum4
  have hfm_R5 : ∀ a, (aPosHR P base ≤ a ∧ a < aInM P base) ∨
      (aScanDegL P base ≤ a ∧ a < aActL P base) ∨
      (aDegHR P base ≤ a ∧ a < aMatchR P base) ∨ (aAdjHR P base ≤ a ∧ a < aHK P base) →
      x5.mem a = x.mem a := fun a ha =>
    hfm_to5 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
      (by wram_omega) (by wram_omega) (by wram_omega)
  have hfm14_arr : ∀ a, aPosHL P base ≤ a → x4.mem a = x.mem a := fun a _ =>
    hfm14 a (by wram_omega) (by wram_omega)
  have hdegL_y5 : ∀ u' < P.nL, y.mem (aDegHL P base + u') = x5.mem (aDegHL P base + u') :=
    fun _ _ => hL_y5 _ (by wram_omega)
  have hdegR_y6 : ∀ v' < P.nR, y.mem (aDegHR P base + v') = x6.mem (aDegHR P base + v') :=
    fun _ _ => hR_y6 _ (by wram_omega)
  have hdegL_4 : ∀ u' < P.nL, x4.mem (aDegHL P base + u') = x.mem (aDegHL P base + u') :=
    fun _ _ => hfm14_arr _ (by wram_omega)
  have hdegR_5 : ∀ v' < P.nR, x5.mem (aDegHR P base + v') = x.mem (aDegHR P base + v') :=
    fun _ _ => hfm_R5 _ (by wram_omega)
  have hdu_pos : 1 ≤ x.mem (aDegHL P base + u) := hdegL_4 u hu_lt ▸ hdu_pos5
  have hdv_pos : 1 ≤ x.mem (aDegHR P base + v) := hdegR_5 v hv_lt ▸ hdv_pos6
  have hdu_y : y.mem (aDegHL P base + u) = x.mem (aDegHL P base + u) - 1 := by
    rw [hdegL_y5 u hu_lt, hdu5, hdegL_4 u hu_lt]
  have hdv_y : y.mem (aDegHR P base + v) = x.mem (aDegHR P base + v) - 1 := by
    rw [hdegR_y6 v hv_lt, hdv6, hdegR_5 v hv_lt]
  have hdL_oth : ∀ u' < P.nL, u' ≠ u → y.mem (aDegHL P base + u') = x.mem (aDegHL P base + u') :=
    fun u' hu' hne => by rw [hdegL_y5 u' hu', hdL_oth5 u' hu' hne, hdegL_4 u' hu']
  have hdR_oth : ∀ v' < P.nR, v' ≠ v → y.mem (aDegHR P base + v') = x.mem (aDegHR P base + v') :=
    fun v' hv' hne => by rw [hdegR_y6 v' hv', hdR_oth6 v' hv' hne, hdegR_5 v' hv']
  have hscL_eq : ∀ u' < P.nL, y.mem (aScanDegL P base + u') = x.mem (aScanDegL P base + u') :=
    fun _ _ => (hL_y5 _ (by wram_omega)).trans (hfm_R5 _ (by wram_omega))
  have hscR_eq : ∀ v' < P.nR, y.mem (aScanDegR P base + v') = x.mem (aScanDegR P base + v') :=
    fun _ _ => (hR_y6 _ (by wram_omega)).trans
      ((hf65 _ (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
        (by wram_omega)).trans (hfm_R5 _ (by wram_omega)))
  have hy6_L : ∀ a, aDegHL P base ≤ a ∧ a < aActL P base → y.mem a = x6.mem a :=
    fun a _ => (hfy7_out a (by wram_omega)).trans (hf76_out a (by wram_omega))
  have hinScL_u : P.gamma < y.mem (aScanDegL P base + u) - y.mem (aDegHL P base + u) →
      y.mem (aInScL P base + u) = 1 := fun hgt => by
    rw [hfy7_out _ (by wram_omega)]
    refine hinScL_u7 ?_
    rwa [← hy6_L (aScanDegL P base + u) (by wram_omega),
      ← hy6_L (aDegHL P base + u) (by wram_omega)]
  have hinScR_v : P.gamma < y.mem (aScanDegR P base + v) - y.mem (aDegHR P base + v) →
      y.mem (aInScR P base + v) = 1 := fun hgt =>
    hinScR_vy (by
      rwa [← hfy7_out (aScanDegR P base + v) (by wram_omega),
        ← hfy7_out (aDegHR P base + v) (by wram_omega)])
  have hinScL_mono : ∀ u' < P.nL, x.mem (aInScL P base + u') = 1 → y.mem (aInScL P base + u') = 1 :=
    fun u' hu' h1' => by
      have h6 : x6.mem (aInScL P base + u') = 1 := (h6_inSL u' hu').trans h1'
      rw [hfy7_out _ (by wram_omega)]
      by_cases h' : u' = u
      · subst h'
        exact hinScL_m7 h6
      · rw [hf76 _ (by wram_omega) (by omega) (by wram_omega)]
        exact h6
  have hscLLen_le : y.mem (base + sScLLen) ≤ x.mem (base + sScLLen) + 1 := by
    rw [hfy7_out _ (by wram_omega)]
    omega
  have hscRLen_le : y.mem (base + sScRLen) ≤ x.mem (base + sScRLen) + 1 := by
    have h7 : x7.mem (base + sScRLen) = x.mem (base + sScRLen) :=
      (hf76_out _ (by wram_omega)).trans h6_scRL
    omega
  have hpot_pair := potMaint_removeFromH hu_lt hv_lt (hmfy _ (by wram_omega))
    hnumH_y hnumH_pos hnumH_le_g hdu_pos hdv_pos hdu_y hdv_y hdL_oth hdR_oth hscL_eq hscR_eq
    (hs.scanDegL_ge ⟨u, hu_lt⟩) (hs.scanDegR_ge ⟨v, hv_lt⟩)
    (hov_eq _ (Or.inl rfl)) (hov_eq _ (Or.inr (Or.inl rfl))) hscLLen_le hscRLen_le
  clear h6_scLL h6_scDL h6_scDR h6_scRL h6_scSR h6_inSL hscLLen7 hscRLeny hscLLen_le hscRLen_le
    hfm_to5 hf65 hfm14 hdu_pos5 hdv_pos6 hdu5 hdv6 hdL_oth5 hdR_oth6 hinScL_u7 hinScL_m7
    hdegL_y5 hdegR_y6 hdegL_4 hdegR_5 hy6_L hf76 hfy7_out hnumH_le_g
  refine ⟨y, he_exec, by_,
    fun i h1' h2' h3' h4' h5' h6' => (rry i h1' h2' h3').trans (hrr7 i h1' h2' h3' h4' h5' h6'),
    hmfy, hsub_y, by simp [hinH_y h hh_lt], fun k hk hne => by simp [hinH_y k hk, hne],
    hdu_pos, hdv_pos, hdu_y, hdv_y, hdL_oth, hdR_oth, hscL_eq, hscR_eq,
    fun _ _ => hov_eq _ (by wram_omega), fun _ _ => hov_eq _ (by wram_omega),
    hinScL_u, hinScR_v, hinScL_mono, ?_, hpot_pair.1, hpot_pair.2, ⟨hnumH_y, hnumH_pos⟩, ?_, ?_⟩
  · intro v' hv' h1'
    have h7 : x7.mem (aInScR P base + v') = 1 :=
      (hf76_out _ (by wram_omega)).trans ((h6_inSR v' hv').trans h1')
    by_cases h' : v' = v
    · subst h'
      exact hinScR_my h7
    · rw [hfy7 _ (by wram_omega) (by omega) (by wram_omega)]
      exact h7
  · intro q hq
    have hp_lt : x.mem (aPosHL P base + h) < x.mem (aDegHL P base + u) :=
      hu_eq ▸ (hs.posHL_valid ⟨h, hh_lt⟩ hin1).1
    have hdeg_le := hs.degHL_le ⟨u, hu_lt⟩
    have hq_lt : u * P.betaScan + q < P.nL * P.betaScan := by stride_omega
    have hq4 : q < x4.mem (aPosHL P base + h) := by
      rwa [hfm14_arr _ (by wram_omega)]
    rw [hL_y5 _ (by wram_omega), hadjL_pre5 q hq4, hfm14_arr _ (by wram_omega)]
  · intro q hq
    have hp_lt : x.mem (aPosHR P base + h) < x.mem (aDegHR P base + v) :=
      hv_eq ▸ (hs.posHR_valid ⟨h, hh_lt⟩ hin1).1
    have hdeg_le := hs.degHR_le ⟨v, hv_lt⟩
    have hq_lt : v * P.betaScan + q < P.nR * P.betaScan := by stride_omega
    have hq5 : q < x5.mem (aPosHR P base + h) := by
      rwa [hfm_R5 _ (by wram_omega)]
    rw [hR_y6 _ (by wram_omega), hadjR_pre6 q hq5, hfm_R5 _ (by wram_omega)]

/-- Inner loop body of `overfullScanSideCode`: inspects `adjH[rTmp2 * betaScan + rIdx]`. -/
private def overfullScanBody (adjPtr : ℕ) : Code .standard 48 :=
  .seq (ram[ rVal ← rTmp2 * rBetaScan; rVal ← rVal + rIdx ])
    (.seq (loadArr rH adjPtr rVal)
      (.seq (ram[ rH ← rH - rOne ])
        (.seq (loadArr rU pUEnd rH)
          (.seq (loadArr rV pVEnd rH)
            (.seq (loadArr rVal pDegHL rU)
              (.seq (loadArr rVal2 pDegHR rV)
                (.seq (ram[ rVal ← rVal + rVal2 ])
                  (.branch (.lt rBeta rVal)
                    (.seq removeFromHCode (ram[ rLim ← rLim - rOne ]))
                    (ram[ rIdx ← rIdx + rOne ])))))))))

/-- Pop one vertex from `ovStackL/R` and remove any overfull incident `H`-edges. -/
private def overfullScanSideCode (isLeft : Bool) : Code .standard 48 :=
  let (flagPtr, stackPtr, lenSlot, degPtr, adjPtr) :=
    if isLeft then (pInOvL, pOvStackL, sOvLLen, pDegHL, pAdjHL)
    else (pInOvR, pOvStackR, sOvRLen, pDegHR, pAdjHR)
  .seq (popStackCode flagPtr stackPtr lenSlot rTmp2)
    (.seq (ram[ rIdx ← rZero ])
      (.seq (loadArr rLim degPtr rTmp2)
        (.loop (.lt rIdx rLim) (overfullScanBody adjPtr))))

private def overfullLoopInv (isLeft : Bool) (P : Params) (base xV idx : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  (∀ q < idx, ∀ h : Fin P.maxEdges,
    mem ((if isLeft then aAdjHL P base else aAdjHR P base) + xV * P.betaScan + q) = h.val + 1 →
    mem (aDegHL P base + mem (aUEnd P base + h.val)) +
      mem (aDegHR P base + mem (aVEnd P base + h.val)) ≤ P.beta) ∧
  (∀ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 1 → mem (aInH P base + h.val) = 1 →
    P.beta < mem (aDegHL P base + mem (aUEnd P base + h.val)) +
      mem (aDegHR P base + mem (aVEnd P base + h.val)) →
    mem (aInOvL P base + mem (aUEnd P base + h.val)) = 1 ∨
      mem (aInOvR P base + mem (aVEnd P base + h.val)) = 1 ∨
      (mem ((if isLeft then aUEnd P base else aVEnd P base) + h.val) = xV ∧
        idx ≤ mem ((if isLeft then aPosHL P base else aPosHR P base) + h.val))) ∧
  (∀ u : Fin P.nL, P.gamma < mem (aScanDegL P base + u.val) - mem (aDegHL P base + u.val) →
    mem (aInScL P base + u.val) = 1) ∧
  (∀ v : Fin P.nR, P.gamma < mem (aScanDegR P base + v.val) - mem (aDegHR P base + v.val) →
    mem (aInScR P base + v.val) = 1) ∧
  (∀ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 1 → mem (aInH P base + h.val) = 0 →
    P.betaScan ≤ mem (aScanDegL P base + mem (aUEnd P base + h.val)) +
      mem (aScanDegR P base + mem (aVEnd P base + h.val)))

private theorem exec_loadDegSum_step {P : Params} {w base h : ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (hh : x.regs rH = h)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hh_lt : h < P.maxEdges) (hal : x.mem (aAlive P base + h) = 1) :
    ∃ x' : Data 48,
      (∀ {cTail : Code .standard 48} {z : Data 48} {Tb : ℕ}, ExecWithin w cTail x' z Tb →
        ExecWithin w (.seq (loadArr rU pUEnd rH) (.seq (loadArr rV pVEnd rH)
          (.seq (loadArr rVal pDegHL rU) (.seq (loadArr rVal2 pDegHR rV)
            (.seq (ram[ rVal ← rVal + rVal2 ]) cTail))))) x z (21 + Tb)) ∧
      x'.mem = x.mem ∧
      x'.regs rBase = base ∧
      x'.regs rU = x.mem (aUEnd P base + h) ∧
      x'.regs rV = x.mem (aVEnd P base + h) ∧
      x'.regs rVal = x.mem (aDegHL P base + x.mem (aUEnd P base + h)) +
        x.mem (aDegHR P base + x.mem (aVEnd P base + h)) ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rU → i ≠ rV →
        x'.regs i = x.regs i) := by
  have hfk := fits_aHK hw
  have hbeta := P.hBeta
  set u := x.mem (aUEnd P base + h)
  set v := x.mem (aVEnd P base + h)
  have hu_lt : u < P.nL := (hp.ends_lt ⟨h, hh_lt⟩ hal).1
  have hv_lt : v < P.nR := (hp.ends_lt ⟨h, hh_lt⟩ hal).2
  have hpU : x.mem (base + pUEnd) = aUEnd P base := hhdr.ptr_eq (by decide) (by decide) rfl
  have hpV : x.mem (base + pVEnd) = aVEnd P base := hhdr.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x4, e4, m4, b4, rv4, rr4⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := pUEnd) (idxVal := h) (dst := rU) (idx := rH) (x := x)
    (by decide) (by decide) hb hh (by wram_omega) (hpU.symm ▸ by wram_omega)
  rw [hpU] at rv4
  obtain ⟨x5, e5, m5, b5, rv5, rr5⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := pVEnd) (idxVal := h) (dst := rV) (idx := rH) (x := x4)
    (by decide) (by decide) b4 ((rr4 rH (by decide) (by decide)).trans hh)
    (by wram_omega) ((m4 ▸ hpV).symm ▸ by wram_omega)
  rw [m4, hpV] at rv5
  have hm5 : x5.mem = x.mem := m5.trans m4
  have hpDL5 : x5.mem (base + pDegHL) = aDegHL P base :=
    hm5 ▸ hhdr.ptr_eq (by decide) (by decide) rfl
  have hpDR5 : x5.mem (base + pDegHR) = aDegHR P base :=
    hm5 ▸ hhdr.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x6, e6, m6, b6, rv6, rr6⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := pDegHL) (idxVal := u) (dst := rVal) (idx := rU) (x := x5)
    (by decide) (by decide) b5 ((rr5 rU (by decide) (by decide)).trans rv4)
    (by wram_omega) (hpDL5.symm ▸ by wram_omega)
  rw [hpDL5, hm5] at rv6
  obtain ⟨x7, e7, m7, b7, rv7, rr7⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := pDegHR) (idxVal := v) (dst := rVal2) (idx := rV) (x := x6)
    (by decide) (by decide) b6 ((rr6 rV (by decide) (by decide)).trans rv5)
    (by wram_omega) ((m6 ▸ hpDR5).symm ▸ by wram_omega)
  rw [m6, hpDR5, hm5] at rv7
  have hrv6_7 : x7.regs rVal = x.mem (aDegHL P base + u) :=
    (rr7 rVal (by decide) (by decide)).trans rv6
  let x8 := x7.set rVal (x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v))
  have e8 : ExecWithin w (ram[ rVal ← rVal + rVal2 ] : Code .standard 48) x7 x8 1 := by
    refine WP.execWithin ?_
    have h1' : x.mem (aDegHL P base + u) ≤ P.betaScan := hs.degHL_le ⟨u, hu_lt⟩
    have h2' : x.mem (aDegHR P base + v) ≤ P.betaScan := hs.degHR_le ⟨v, hv_lt⟩
    have hf : Fits w (x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v)) := by wram_omega
    wram_exec [hrv6_7, rv7, hf]
    rfl
  refine ⟨x8, fun hbr => (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq hbr))))).mono (by omega),
    m7.trans (m6.trans hm5), by wram_simp [x8, b7], ?_, ?_, by wram_simp [x8], ?_⟩
  · dsimp only [x8, Data.set]
    rw [Function.update_of_ne (by decide), rr7 rU (by decide) (by decide),
      rr6 rU (by decide) (by decide), rr5 rU (by decide) (by decide)]
    exact rv4
  · dsimp only [x8, Data.set]
    rw [Function.update_of_ne (by decide), rr7 rV (by decide) (by decide),
      rr6 rV (by decide) (by decide)]
    exact rv5
  · intro i h1' h2' h3' h4' h5'
    dsimp only [x8, Data.set]
    rw [Function.update_of_ne h2', rr7 i h1' h3', rr6 i h1' h2', rr5 i h1' h5', rr4 i h1' h4']

private def stackLenSlot (isOv isLeft : Bool) : ℕ :=
  match isOv, isLeft with
  | true, true => sOvLLen
  | true, false => sOvRLen
  | false, true => sScLLen
  | false, false => sScRLen

private def stackFlagBase (P : Params) (base : ℕ) (isOv isLeft : Bool) : ℕ :=
  match isOv, isLeft with
  | true, true => aInOvL P base
  | true, false => aInOvR P base
  | false, true => aInScL P base
  | false, false => aInScR P base

private theorem memPotMaint_stackPop {P : Params} {base v : ℕ} (isOv isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hv : v < if isLeft then P.nL else P.nR)
    (hpos : 0 < m2 (base + stackLenSlot isOv isLeft))
    (hlen : m1 (base + stackLenSlot isOv isLeft) = m2 (base + stackLenSlot isOv isLeft) - 1)
    (fm : ∀ a, a ≠ base + stackLenSlot isOv isLeft → a ≠ stackFlagBase P base isOv isLeft + v →
      m1 a = m2 a) :
    memPotMaint P base m1 + (if isOv then P.cOv else 80) = memPotMaint P base m2 := by
  have hkeep : ∀ a, (a = base + sNumG ∨ a = base + sNumH ∨
      (aDegHL P base ≤ a ∧ a < aActL P base) ∨ (aDegHR P base ≤ a ∧ a < aActR P base)) →
      m1 a = m2 a := fun a ha =>
    fm a (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> wram_omega)
      (by
        cases isOv <;> cases isLeft <;>
          simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> wram_omega)
  unfold memPotMaint
  rw [hkeep (base + sNumG) (by wram_omega), hkeep (base + sNumH) (by wram_omega)]
  have hEq (arr cap : ℕ)
      (hrng : aDegHL P base ≤ arr ∧ arr + cap ≤ aActL P base ∨
        aDegHR P base ≤ arr ∧ arr + cap ≤ aActR P base) (i : Fin cap) :
      m1 (arr + i.val) = m2 (arr + i.val) :=
    hkeep (arr + i.val) (by
      have := i.isLt
      wram_omega)
  simp only [hEq (aDegHL P base) P.nL (by wram_omega), hEq (aDegHR P base) P.nR (by wram_omega),
    hEq (aScanDegL P base) P.nL (by wram_omega), hEq (aScanDegR P base) P.nR (by wram_omega)]
  cases isOv <;> cases isLeft <;>
    simp only [stackLenSlot, stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv hpos hlen fm ⊢
  · rw [fm (base + sOvLLen) (by wram_omega) (by wram_omega),
      fm (base + sOvRLen) (by wram_omega) (by wram_omega),
      fm (base + sScLLen) (by wram_omega) (by wram_omega), hlen]
    omega
  · rw [fm (base + sOvLLen) (by wram_omega) (by wram_omega),
      fm (base + sOvRLen) (by wram_omega) (by wram_omega),
      fm (base + sScRLen) (by wram_omega) (by wram_omega), hlen]
    omega
  · rw [fm (base + sOvLLen) (by wram_omega) (by wram_omega),
      fm (base + sScLLen) (by wram_omega) (by wram_omega),
      fm (base + sScRLen) (by wram_omega) (by wram_omega), hlen]
    have hmul : P.cOv * (m2 (base + sOvLLen) + (m2 (base + sOvRLen) - 1)) + P.cOv =
        P.cOv * (m2 (base + sOvLLen) + m2 (base + sOvRLen)) := by
      have : (m2 (base + sOvLLen) + (m2 (base + sOvRLen) - 1)) + 1 =
          m2 (base + sOvLLen) + m2 (base + sOvRLen) := by omega
      rw [← Nat.mul_add_one, this]
    omega
  · rw [fm (base + sOvRLen) (by wram_omega) (by wram_omega),
      fm (base + sScLLen) (by wram_omega) (by wram_omega),
      fm (base + sScRLen) (by wram_omega) (by wram_omega), hlen]
    have hmul : P.cOv * ((m2 (base + sOvLLen) - 1) + m2 (base + sOvRLen)) + P.cOv =
        P.cOv * (m2 (base + sOvLLen) + m2 (base + sOvRLen)) := by
      have : ((m2 (base + sOvLLen) - 1) + m2 (base + sOvRLen)) + 1 =
          m2 (base + sOvLLen) + m2 (base + sOvRLen) := by omega
      rw [← Nat.mul_add_one, this]
    omega

private theorem subgraphInv_edge_eq {P : Params} {base : ℕ} {m1 m2 : ℕ → ℕ}
    (hs : SubgraphInv P base m2)
    (hnum : m1 (base + sNumH) = m2 (base + sNumH))
    (halive : ∀ k < P.maxEdges, m1 (aAlive P base + k) = m2 (aAlive P base + k))
    (hinH : ∀ k < P.maxEdges, m1 (aInH P base + k) = m2 (aInH P base + k)) :
    (∀ k : Fin P.maxEdges, m1 (aInH P base + k.val) = 0 ∨ m1 (aInH P base + k.val) = 1) ∧
      (∀ k : Fin P.maxEdges, m1 (aInH P base + k.val) = 1 → m1 (aAlive P base + k.val) = 1) ∧
      m1 (base + sNumH) = (Finset.univ.filter fun k : Fin P.maxEdges =>
        m1 (aInH P base + k.val) = 1).card := by
  refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · rw [hinH k.val k.isLt]
    exact hs.inH_bool k
  · rw [hinH k.val k.isLt] at hk
    rw [halive k.val k.isLt]
    exact hs.inH_alive k hk
  · rw [hnum, hs.numH_eq]
    exact congrArg Finset.card (Finset.filter_congr fun k _ => by rw [hinH k.val k.isLt])

private theorem subgraphInv_stackPop {P : Params} {base v : ℕ} (isOv isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hp : PoolInv P base m2) (hs : SubgraphInv P base m2)
    (hv : v < if isLeft then P.nL else P.nR)
    (fm : ∀ a, a ≠ base + stackLenSlot isOv isLeft → a ≠ stackFlagBase P base isOv isLeft + v →
      m1 a = m2 a)
    (hst : StackInv (if isLeft then P.nL else P.nR) (m1 (base + stackLenSlot isOv isLeft))
      (fun i => m1 ((if isOv then (if isLeft then aOvStackL P base else aOvStackR P base)
        else (if isLeft then aScStackL P base else aScStackR P base)) + i))
      (fun u => m1 (stackFlagBase P base isOv isLeft + u))) :
    SubgraphInv P base m1 := by
  have hneq : ∀ a, (a < base + sOvLLen ∨ (aUEnd P base ≤ a ∧ a < aOvStackL P base) ∨
      (aRightBase P base ≤ a ∧ a < aOvStackR P base) ∨
      (aAdjHL P base ≤ a ∧ a < aHK P base)) → m1 a = m2 a := fun a ha =>
    fm a (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> wram_omega)
      (by
        cases isOv <;> cases isLeft <;>
          simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> wram_omega)
  obtain ⟨hinB, hinA, hnumE⟩ := subgraphInv_edge_eq hs (hneq _ (by wram_omega))
    (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega))
  refine SubgraphInv.of_parts hinB hinA hnumE
    ((hs.adjLeft hp).of_eq (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega))
      (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega))
      (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega)))
    ((hs.adjRight hp).of_eq (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega))
      (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega))
      (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega)))
    (hs.actLeft.of_eq (hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega))
      (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega)))
    (hs.actRight.of_eq (hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega))
      (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega)))
    ?_ ?_ ?_ ?_
  all_goals
    have _ := hs.ovLLen_le
    have _ := hs.ovRLen_le
    have _ := hs.scLLen_le
    have _ := hs.scRLen_le
    cases isOv <;> cases isLeft <;>
      simp only [stackLenSlot, stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv fm hst ⊢
    all_goals first
      | exact hst
      | exact StackInv.of_eq
          (by first | exact hs.ovLStack | exact hs.ovRStack | exact hs.scLStack | exact hs.scRStack)
          (fm _ (by wram_omega) (by wram_omega))
          (fun _ _ => fm _ (by wram_omega) (by wram_omega))
          (fun _ _ => fm _ (by wram_omega) (by wram_omega))

private theorem edcs_stackPop_setup (isOv isLeft : Bool) {P : Params} {w base : ℕ}
    (hw : Fits w (P.wordBound base)) {m : ℕ → ℕ}
    (hhdr : HdrInv P base m) (hs : SubgraphInv P base m) :
    let flagPtr := if isOv then (if isLeft then pInOvL else pInOvR)
      else (if isLeft then pInScL else pInScR)
    let stackPtr := if isOv then (if isLeft then pOvStackL else pOvStackR)
      else (if isLeft then pScStackL else pScStackR)
    let lenSlot := if isOv then (if isLeft then sOvLLen else sOvRLen)
      else (if isLeft then sScLLen else sScRLen)
    let cap := if isLeft then P.nL else P.nR
    let sB := if isOv then (if isLeft then aOvStackL P base else aOvStackR P base)
      else (if isLeft then aScStackL P base else aScStackR P base)
    let fB := if isOv then (if isLeft then aInOvL P base else aInOvR P base)
      else (if isLeft then aInScL P base else aInScR P base)
    m (base + stackPtr) = sB ∧ m (base + flagPtr) = fB ∧
    (∀ a b, a < cap → b < cap → sB + a ≠ fB + b) ∧
    (∀ a < cap, base + lenSlot ≠ sB + a ∧ base + lenSlot ≠ fB + a) ∧
    (∀ a < cap, base + flagPtr ≠ sB + a ∧ base + flagPtr ≠ fB + a ∧
      base + lenSlot ≠ base + flagPtr ∧ base + lenSlot ≠ base + stackPtr) ∧
    StackInv cap (m (base + lenSlot)) (fun i => m (sB + i)) (fun u => m (fB + u)) ∧
    (Fits w (base + flagPtr) ∧ Fits w (base + stackPtr) ∧ Fits w (base + lenSlot)) ∧
    (Fits w (fB + cap) ∧ Fits w (sB + cap)) := by
  have hd := edcs_workStack_disj P base
  have hfk := fits_aHK hw
  cases isOv <;> cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hhdr.ptr_eq (by decide) (by decide) rfl, hhdr.ptr_eq (by decide) (by decide) rfl,
      hd.2.2.1, hd.2.2.2.1, fun a ha => ⟨(hd.2.2.2.2 a ha).2.2.1, (hd.2.2.2.2 a ha).1,
        (hd.2.2.2.2 a ha).2.2.2.2.1, (hd.2.2.2.2 a ha).2.2.2.2.2⟩, hs.scRStack,
      ⟨fits_hdr hw (by decide), fits_hdr hw (by decide), fits_hdr hw (by decide)⟩,
      ⟨by wram_omega, by wram_omega⟩⟩
  · exact ⟨hhdr.ptr_eq (by decide) (by decide) rfl, hhdr.ptr_eq (by decide) (by decide) rfl,
      hd.2.1.1, hd.2.1.2.1, fun a ha => ⟨(hd.2.1.2.2 a ha).2.2.1, (hd.2.1.2.2 a ha).1,
        (hd.2.1.2.2 a ha).2.2.2.2.1, (hd.2.1.2.2 a ha).2.2.2.2.2⟩, hs.scLStack,
      ⟨fits_hdr hw (by decide), fits_hdr hw (by decide), fits_hdr hw (by decide)⟩,
      ⟨by wram_omega, by wram_omega⟩⟩
  · exact ⟨hhdr.ptr_eq (by decide) (by decide) rfl, hhdr.ptr_eq (by decide) (by decide) rfl,
      hd.1.2.1, hd.1.2.2.1, fun a ha => ⟨(hd.1.2.2.2 a ha).2.2.1, (hd.1.2.2.2 a ha).1,
        (hd.1.2.2.2 a ha).2.2.2.2.1, (hd.1.2.2.2 a ha).2.2.2.2.2⟩, hs.ovRStack,
      ⟨fits_hdr hw (by decide), fits_hdr hw (by decide), fits_hdr hw (by decide)⟩,
      ⟨by wram_omega, by wram_omega⟩⟩
  · exact ⟨hhdr.ptr_eq (by decide) (by decide) rfl, hhdr.ptr_eq (by decide) (by decide) rfl,
      hd.1.1.1, hd.1.1.2.1, fun a ha => ⟨(hd.1.1.2.2 a ha).2.2.1, (hd.1.1.2.2 a ha).1,
        (hd.1.1.2.2 a ha).2.2.2.2.1, (hd.1.1.2.2 a ha).2.2.2.2.2⟩, hs.ovLStack,
      ⟨fits_hdr hw (by decide), fits_hdr hw (by decide), fits_hdr hw (by decide)⟩,
      ⟨by wram_omega, by wram_omega⟩⟩

private theorem stackPop_keep_edge {P : Params} {base v : ℕ} (isOv isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hv : v < if isLeft then P.nL else P.nR)
    (fm : ∀ a, a ≠ base + stackLenSlot isOv isLeft → a ≠ stackFlagBase P base isOv isLeft + v →
      m1 a = m2 a)
    {a : ℕ} (ha : (aUEnd P base ≤ a ∧ a < aPrevL P base) ∨
      (aDegHL P base ≤ a ∧ a < aActL P base) ∨ (aDegHR P base ≤ a ∧ a < aActR P base)) :
    m1 a = m2 a :=
  fm a (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> wram_omega)
    (by
      cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> wram_omega)

private theorem edcs_l2_scan_stackPop {P : Params} {base v : ℕ} (isOv isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hp : PoolInv P base m2) (hmaint : EDCSMaintInv P base m2)
    (hv : v < if isLeft then P.nL else P.nR)
    (fm : ∀ a, a ≠ base + stackLenSlot isOv isLeft → a ≠ stackFlagBase P base isOv isLeft + v →
      m1 a = m2 a) :
    ∀ h : Fin P.maxEdges, m1 (aAlive P base + h.val) = 1 → m1 (aInH P base + h.val) = 0 →
      P.betaScan ≤ m1 (aScanDegL P base + m1 (aUEnd P base + h.val)) +
        m1 (aScanDegR P base + m1 (aVEnd P base + h.val)) := by
  intro h hal hin
  have hkeep := fun a ha => stackPop_keep_edge isOv isLeft hv fm (a := a) ha
  have hh := h.isLt
  have hal' : m2 (aAlive P base + h.val) = 1 := by rwa [hkeep _ (by wram_omega)] at hal
  have hin' : m2 (aInH P base + h.val) = 0 := by rwa [hkeep _ (by wram_omega)] at hin
  have hu0 : m2 (aUEnd P base + h.val) < P.nL := (hp.ends_lt h hal').1
  have hv0 : m2 (aVEnd P base + h.val) < P.nR := (hp.ends_lt h hal').2
  rw [hkeep (aUEnd P base + h.val) (by wram_omega), hkeep (aVEnd P base + h.val) (by wram_omega),
    hkeep (aScanDegL P base + _) (by wram_omega), hkeep (aScanDegR P base + _) (by wram_omega)]
  exact hmaint.l2_scan h hal' hin'

private theorem edcs_p1_prep_stackPop {P : Params} {base v : ℕ} (isOv isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hp : PoolInv P base m2) (hmaint : EDCSMaintInv P base m2)
    (hv : v < if isLeft then P.nL else P.nR)
    (fm : ∀ a, a ≠ base + stackLenSlot isOv isLeft → a ≠ stackFlagBase P base isOv isLeft + v →
      m1 a = m2 a)
    (h : Fin P.maxEdges) (hal : m1 (aAlive P base + h.val) = 1)
    (hin : m1 (aInH P base + h.val) = 1)
    (hgt : P.beta < m1 (aDegHL P base + m1 (aUEnd P base + h.val)) +
      m1 (aDegHR P base + m1 (aVEnd P base + h.val))) :
    m1 (aUEnd P base + h.val) = m2 (aUEnd P base + h.val) ∧
    m1 (aVEnd P base + h.val) = m2 (aVEnd P base + h.val) ∧
    m2 (aUEnd P base + h.val) < P.nL ∧
    m2 (aVEnd P base + h.val) < P.nR ∧
    (m2 (aInOvL P base + m2 (aUEnd P base + h.val)) = 1 ∨
      m2 (aInOvR P base + m2 (aVEnd P base + h.val)) = 1) := by
  have hkeep := fun a ha => stackPop_keep_edge isOv isLeft hv fm (a := a) ha
  have hh := h.isLt
  have hal' : m2 (aAlive P base + h.val) = 1 := by rwa [hkeep _ (by wram_omega)] at hal
  have hin' : m2 (aInH P base + h.val) = 1 := by rwa [hkeep _ (by wram_omega)] at hin
  have hu' : m1 (aUEnd P base + h.val) = m2 (aUEnd P base + h.val) := hkeep _ (by wram_omega)
  have hv' : m1 (aVEnd P base + h.val) = m2 (aVEnd P base + h.val) := hkeep _ (by wram_omega)
  have hu0 : m2 (aUEnd P base + h.val) < P.nL := (hp.ends_lt h hal').1
  have hv0 : m2 (aVEnd P base + h.val) < P.nR := (hp.ends_lt h hal').2
  rw [hu', hv', hkeep (aDegHL P base + _) (by wram_omega),
    hkeep (aDegHR P base + _) (by wram_omega)] at hgt
  exact ⟨hu', hv', hu0, hv0, hmaint.p1_queued h hal' hin' hgt⟩

private theorem exec_overfullScanLoop {isLeft : Bool} {P : Params} {w base xV : ℕ}
    (hw : Fits w (P.wordBound base)) (hxV_lt : xV < if isLeft then P.nL else P.nR)
    {x₀ : Data 48}
    (hb₀ : x₀.regs rBase = base) (h0₀ : x₀.regs rZero = 0) (h1₀ : x₀.regs rOne = 1)
    (hbt₀ : x₀.regs rBeta = P.beta) (hbs₀ : x₀.regs rBetaScan = P.betaScan)
    (hg₀ : x₀.regs rGamma = P.gamma) (hxV₀ : x₀.regs rTmp2 = xV)
    (hlim₀ : x₀.regs rLim = x₀.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV))
    (hle₀ : x₀.regs rIdx ≤ x₀.regs rLim)
    (hhdr₀ : HdrInv P base x₀.mem) (hp₀ : PoolInv P base x₀.mem) (hs₀ : SubgraphInv P base x₀.mem)
    (hinv₀ : overfullLoopInv isLeft P base xV (x₀.regs rIdx) x₀.mem) :
    ∃ y T, ExecWithin w
        (.loop (.lt rIdx rLim) (overfullScanBody (if isLeft then pAdjHL else pAdjHR))) x₀ y T ∧
      y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBeta = P.beta ∧ y.regs rBetaScan = P.betaScan ∧ y.regs rGamma = P.gamma ∧
      MaintFrame P base x₀.mem y.mem ∧ SubgraphInv P base y.mem ∧
      EDCSMaintInv P base y.mem ∧
      T + memPotMaint P base y.mem ≤
        35 * (x₀.regs rLim - x₀.regs rIdx) + 2 + memPotMaint P base x₀.mem := by
  have hfk := fits_aHK hw
  have hbeta := P.hBeta
  let I : Data 48 → Prop := fun s =>
    s.regs rBase = base ∧ s.regs rZero = 0 ∧ s.regs rOne = 1 ∧
    s.regs rBeta = P.beta ∧ s.regs rBetaScan = P.betaScan ∧ s.regs rGamma = P.gamma ∧
    s.regs rTmp2 = xV ∧
    s.regs rLim = s.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV) ∧
    s.regs rIdx ≤ s.regs rLim ∧
    MaintFrame P base x₀.mem s.mem ∧ SubgraphInv P base s.mem ∧
    overfullLoopInv isLeft P base xV (s.regs rIdx) s.mem
  let Φ : Data 48 → ℕ := fun s => 35 * (s.regs rLim - s.regs rIdx) + memPotMaint P base s.mem
  have hbody : ∀ x, I x → (Cond.lt rIdx rLim).Holds x →
      ∃ y T, ExecWithin w (overfullScanBody (if isLeft then pAdjHL else pAdjHR)) x y T ∧
        I y ∧ T + 2 + Φ y ≤ Φ x := by
    intro x ⟨hb, h0, h1, hbt, hbs, hg, hxV, hlim, hle, hmf₀, hs, hinv⟩ hc_loop
    have hhdr : HdrInv P base x.mem := hmf₀.hdr hhdr₀
    have hp : PoolInv P base x.mem := hmf₀.pool hp₀
    rw [Cond.holds_lt] at hc_loop
    have hlt_deg :
        x.regs rIdx < x.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV) := by
      omega
    set idx := x.regs rIdx with hidx_def
    have hdeg_le : x.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV) ≤ P.betaScan := by
      cases isLeft
      · exact hs.degHR_le ⟨xV, hxV_lt⟩
      · exact hs.degHL_le ⟨xV, hxV_lt⟩
    have hslot_lt : xV * P.betaScan + idx < (if isLeft then P.nL else P.nR) * P.betaScan := by
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxV_lt ⊢ <;> stride_omega
    have hslot_fit : Fits w ((if isLeft then aAdjHL P base else aAdjHR P base) +
        (xV * P.betaScan + idx)) := by
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hslot_lt ⊢ <;> wram_omega
    obtain ⟨hEdge, hadj_eq, hin_h, hend_h, hpos_h⟩ :
        ∃ h : Fin P.maxEdges,
          x.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + (xV * P.betaScan + idx))
            = h.val + 1 ∧
          x.mem (aInH P base + h.val) = 1 ∧
          x.mem ((if isLeft then aUEnd P base else aVEnd P base) + h.val) = xV ∧
          x.mem ((if isLeft then aPosHL P base else aPosHR P base) + h.val) = idx := by
      cases isLeft
      · obtain ⟨h, h1', h2', h3', h4'⟩ := hs.adjHR_valid ⟨xV, hxV_lt⟩ idx hlt_deg
        dsimp only at h1' h2' h3' h4'
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨h, by simpa only [Nat.add_assoc] using h1', h2', h3', h4'⟩
      · obtain ⟨h, h1', h2', h3', h4'⟩ := hs.adjHL_valid ⟨xV, hxV_lt⟩ idx hlt_deg
        dsimp only at h1' h2' h3' h4'
        simp only [↓reduceIte]
        exact ⟨h, by simpa only [Nat.add_assoc] using h1', h2', h3', h4'⟩
    have hal_h : x.mem (aAlive P base + hEdge.val) = 1 := hs.inH_alive hEdge hin_h
    set u := x.mem (aUEnd P base + hEdge.val) with hu_def
    set v := x.mem (aVEnd P base + hEdge.val) with hv_def
    have hu_lt : u < P.nL := (hp.ends_lt hEdge hal_h).1
    have hv_lt : v < P.nR := (hp.ends_lt hEdge hal_h).2
    -- Execute prefix of overfullScanBody (29 insts)
    let x1 := (x.set rVal (xV * P.betaScan)).set rVal (xV * P.betaScan + idx)
    have e1 : ExecWithin w (ram[ rVal ← rTmp2 * rBetaScan; rVal ← rVal + rIdx ] : Code .standard 48)
        x x1 2 := exec_mulAdd_step hxV hbs hidx_def.symm (by decide) (by fits) (by fits)
    have hpadj : x1.mem (base + (if isLeft then pAdjHL else pAdjHR)) =
        (if isLeft then aAdjHL P base else aAdjHR P base) := by
      cases isLeft <;> exact hhdr.ptr_eq (by decide) (by decide) rfl
    obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadArr_step (w := w) (base := base)
      (ptrSlot := if isLeft then pAdjHL else pAdjHR) (idxVal := xV * P.betaScan + idx)
      (dst := rH) (idx := rVal) (x := x1) (by decide) (by decide) (by wram_simp [x1, hb])
      (by wram_simp [x1]) (fits_hdr hw (by cases isLeft <;> decide)) (hpadj.symm ▸ hslot_fit)
    rw [hpadj] at rv2
    change x2.regs rH = _ at rv2
    have hrv2 : x2.regs rH = hEdge.val + 1 := rv2.trans hadj_eq
    have h1_2 : x2.regs rOne = 1 := (rr2 rOne (by decide) (by decide)).trans (by wram_simp [x1, h1])
    let x3 := x2.set rH hEdge.val
    have e3 : ExecWithin w (ram[ rH ← rH - rOne ] : Code .standard 48) x2 x3 1 :=
      exec_subOne_step hrv2 h1_2 (by
        have hh := hEdge.isLt
        wram_omega)
    have hm3 : x3.mem = x.mem := m2
    obtain ⟨x8, he_lds, hm8', b8, hu8, hv8, hrVal8, hrr8'⟩ :=
      exec_loadDegSum_step hw (x := x3) (by wram_simp [x3, b2]) (by wram_simp [x3])
        (hm3 ▸ hhdr) (hm3 ▸ hp) (hm3 ▸ hs) hEdge.isLt (hm3 ▸ hal_h)
    have hm8 : x8.mem = x.mem := hm8'.trans hm3
    rw [hm3] at hu8 hv8 hrVal8
    change x8.regs rU = u at hu8
    change x8.regs rV = v at hv8
    have hrr8 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rH → i ≠ rU → i ≠ rV →
        x8.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' => by
      rw [hrr8' i h1' h2' h3' h5' h6']
      dsimp only [x3, Data.set]
      update_simp
      rw [rr2 i h1' h4']
      dsimp only [x1, Data.set]
      update_simp
    have he_wrap : ∀ {z : Data 48} {Tb : ℕ},
        ExecWithin w (.branch (.lt rBeta rVal)
          (.seq removeFromHCode (ram[ rLim ← rLim - rOne ]))
          (ram[ rIdx ← rIdx + rOne ])) x8 z Tb →
        ExecWithin w (overfullScanBody (if isLeft then pAdjHL else pAdjHR)) x z (29 + Tb) :=
      fun hbr => (e1.seq (e2.seq (e3.seq (he_lds hbr)))).mono (by omega)
    clear e1 e2 e3 he_lds
    by_cases hgt : P.beta < x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v)
    · have hc_br : (Cond.lt rBeta rVal).Holds x8 := by
        rw [Cond.holds_lt,
          hrr8 rBeta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbt,
          hrVal8]
        exact hgt
      have hh8 : x8.regs rH = hEdge.val := by
        rw [hrr8' rH (by decide) (by decide) (by decide) (by decide) (by decide)]
        wram_simp [x3]
      obtain ⟨x9, e9, b9, rr9, hmf9, hs9, hin0_9, hinOth9, hduP, hdvP, hdu9, hdv9, hdLO9, hdRO9,
          hscL9, hscR9, hovL9, hovR9, hscLu9, hscRv9, hscLm9, hscRm9, hpot9, _, _,
          hadjLpre9, hadjRpre9⟩ :=
        exec_removeFromHCode hw (x := x8) b8
          ((hrr8 rZero
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0)
          ((hrr8 rOne
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
          hh8 hu8 hv8
          ((hrr8 rBetaScan
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbs)
          ((hrr8 rGamma
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hg)
          (hm8 ▸ hhdr) (hm8 ▸ hp) (hm8 ▸ hs) hEdge.isLt (hm8 ▸ hin_h) (hm8 ▸ rfl) (hm8 ▸ rfl)
      rw [hm8] at hmf9 hinOth9 hduP hdvP hdu9 hdv9 hdLO9 hdRO9 hscL9 hscR9 hovL9 hovR9
      rw [hm8] at hscLm9 hscRm9 hpot9 hadjLpre9 hadjRpre9
      have hrr9 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
          i ≠ rTmp1 → i ≠ rH → i ≠ rU → i ≠ rV → x9.regs i = x.regs i :=
        fun i h1' h2' h3' h4' h5' h6' h7' h8' h9' =>
          (rr9 i h1' h2' h3' h4' h5' h6').trans (hrr8 i h1' h2' h3' h7' h8' h9')
      have hlim9 : x9.regs rLim = x.regs rLim :=
        hrr9 rLim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      have h1_9 : x9.regs rOne = 1 :=
        (hrr9 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans h1
      let x10 := x9.set rLim (x.regs rLim - 1)
      have e10 : ExecWithin w (ram[ rLim ← rLim - rOne ] : Code .standard 48) x9 x10 1 :=
        exec_subOne_step hlim9 h1_9 (by wram_omega)
      have hrr10 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
          i ≠ rTmp1 → i ≠ rH → i ≠ rU → i ≠ rV → i ≠ rLim → x10.regs i = x.regs i :=
        fun i h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' => by
          dsimp only [x10, Data.set]
          rw [Function.update_of_ne h10']
          exact hrr9 i h1' h2' h3' h4' h5' h6' h7' h8' h9'
      have hdeg_le9 : ∀ u' < P.nL, x9.mem (aDegHL P base + u') ≤ x.mem (aDegHL P base + u') :=
        fun u' hu' => by
          by_cases h' : u' = u
          · subst h'
            omega
          · rw [hdLO9 u' hu' h']
      have hdegR_le9 : ∀ v' < P.nR, x9.mem (aDegHR P base + v') ≤ x.mem (aDegHR P base + v') :=
        fun v' hv' => by
          by_cases h' : v' = v
          · subst h'
            omega
          · rw [hdRO9 v' hv' h']
      have hlim10 : x10.regs rLim =
          x10.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV) := by
        have h1' : x10.regs rLim = x.regs rLim - 1 := by wram_simp [x10]
        rw [h1', hlim]
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at hend_h ⊢
          have : v = xV := hend_h
          subst this
          exact hdv9.symm
        · simp only [↓reduceIte] at hend_h ⊢
          have : u = xV := hend_h
          subst this
          exact hdu9.symm
      have hidx10 : x10.regs rIdx = idx :=
        hrr10 rIdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
      have hinv10 : overfullLoopInv isLeft P base xV (x10.regs rIdx) x9.mem := by
        rw [hidx10]
        have hq_eq : ∀ q < idx,
            x9.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + xV * P.betaScan + q) =
              x.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + xV * P.betaScan + q) := by
          intro q hq
          cases isLeft
          · simp only [Bool.false_eq_true, ↓reduceIte] at hend_h hpos_h ⊢
            have : v = xV := hend_h
            subst this
            simpa only [Nat.add_assoc] using hadjRpre9 q (by omega)
          · simp only [↓reduceIte] at hend_h hpos_h ⊢
            have : u = xV := hend_h
            subst this
            simpa only [Nat.add_assoc] using hadjLpre9 q (by omega)
        have hclause1 : ∀ q < idx, ∀ k : Fin P.maxEdges,
            x9.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + xV * P.betaScan + q)
              = k.val + 1 →
            x9.mem (aDegHL P base + x9.mem (aUEnd P base + k.val)) +
              x9.mem (aDegHR P base + x9.mem (aVEnd P base + k.val)) ≤ P.beta := by
          intro q hq k hk
          rw [hq_eq q hq] at hk
          have hal_k : x.mem (aAlive P base + k.val) = 1 := by
            cases isLeft
            · simp only [Bool.false_eq_true, ↓reduceIte] at hk hlt_deg
              obtain ⟨k', h1', h2', _, _⟩ := hs.adjHR_valid ⟨xV, hxV_lt⟩ q (lt_trans hq hlt_deg)
              have hk_eq : k = k' := Fin.ext (by
                rw [h1'] at hk
                omega)
              rw [hk_eq]
              exact hs.inH_alive k' h2'
            · simp only [↓reduceIte] at hk hlt_deg
              obtain ⟨k', h1', h2', _, _⟩ := hs.adjHL_valid ⟨xV, hxV_lt⟩ q (lt_trans hq hlt_deg)
              have hk_eq : k = k' := Fin.ext (by
                rw [h1'] at hk
                omega)
              rw [hk_eq]
              exact hs.inH_alive k' h2'
          have hk_lt := k.isLt
          rw [hmf9 (aUEnd P base + k.val) (by wram_omega),
            hmf9 (aVEnd P base + k.val) (by wram_omega)]
          exact le_trans (Nat.add_le_add (hdeg_le9 _ (hp.ends_lt k hal_k).1)
            (hdegR_le9 _ (hp.ends_lt k hal_k).2)) (hinv.1 q hq k hk)
        have hkeep9 : ∀ k : Fin P.maxEdges, x9.mem (aAlive P base + k.val) = 1 →
            x9.mem (aUEnd P base + k.val) = x.mem (aUEnd P base + k.val) ∧
            x9.mem (aVEnd P base + k.val) = x.mem (aVEnd P base + k.val) ∧
            x.mem (aAlive P base + k.val) = 1 := by
          intro k hal_k
          have := k.isLt
          exact ⟨hmf9 _ (by wram_omega), hmf9 _ (by wram_omega),
            (hmf9 _ (by wram_omega)).symm.trans hal_k⟩
        refine ⟨hclause1, ?_, ?_, ?_, ?_⟩
        · intro k hal_k hin_k hgt_k
          obtain ⟨hku, hkv, hal_old⟩ := hkeep9 k hal_k
          have hne_h : k.val ≠ hEdge.val := fun heq => by
            rw [heq, hin0_9] at hin_k
            omega
          have hin_old : x.mem (aInH P base + k.val) = 1 := by
            rwa [hinOth9 k.val k.isLt hne_h] at hin_k
          have hgt_old : P.beta < x.mem (aDegHL P base + x.mem (aUEnd P base + k.val)) +
              x.mem (aDegHR P base + x.mem (aVEnd P base + k.val)) := by
            rw [hku, hkv] at hgt_k
            have := hdeg_le9 _ (hp.ends_lt k hal_old).1
            have := hdegR_le9 _ (hp.ends_lt k hal_old).2
            omega
          rcases hinv.2.1 k hal_old hin_old hgt_old with hL | hR | ⟨hend_k, _⟩
          · left
            rw [hku, hovL9 _ (hp.ends_lt k hal_old).1]
            exact hL
          · right
            left
            rw [hkv, hovR9 _ (hp.ends_lt k hal_old).2]
            exact hR
          · right
            right
            refine ⟨by cases isLeft <;> simpa [hku, hkv] using hend_k, ?_⟩
            by_contra hlt_p
            have hp_lt : x9.mem ((if isLeft then aPosHL P base else aPosHR P base) + k.val) < idx :=
              by omega
            have hadj_k : x9.mem ((if isLeft then aAdjHL P base else aAdjHR P base) +
                xV * P.betaScan +
                x9.mem ((if isLeft then aPosHL P base else aPosHR P base) + k.val)) =
                k.val + 1 := by
              cases isLeft
              · have hpv := hs9.posHR_valid k hin_k
                simp only [Bool.false_eq_true, ↓reduceIte] at hend_k ⊢
                rw [hkv, hend_k] at hpv
                exact hpv.2
              · have hpv := hs9.posHL_valid k hin_k
                simp only [↓reduceIte] at hend_k ⊢
                rw [hku, hend_k] at hpv
                exact hpv.2
            have := hclause1 _ hp_lt k hadj_k
            omega
        · intro u' hgt'
          by_cases h' : u'.val = u
          · rw [h']
            exact hscLu9 (by rwa [← h'])
          · rw [hscL9 u'.val u'.isLt, hdLO9 u'.val u'.isLt h'] at hgt'
            exact hscLm9 u'.val u'.isLt (hinv.2.2.1 u' hgt')
        · intro v' hgt'
          by_cases h' : v'.val = v
          · rw [h']
            exact hscRv9 (by rwa [← h'])
          · rw [hscR9 v'.val v'.isLt, hdRO9 v'.val v'.isLt h'] at hgt'
            exact hscRm9 v'.val v'.isLt (hinv.2.2.2.1 v' hgt')
        · intro k hal_k hin0_k
          obtain ⟨hku, hkv, hal_old⟩ := hkeep9 k hal_k
          rw [hku, hkv, hscL9 _ (hp.ends_lt k hal_old).1, hscR9 _ (hp.ends_lt k hal_old).2]
          by_cases hkh : k.val = hEdge.val
          · rw [hkh, ← hu_def, ← hv_def]
            have h1' : x.mem (aDegHL P base + u) ≤ x.mem (aScanDegL P base + u) :=
              hs.scanDegL_ge ⟨u, hu_lt⟩
            have h2' : x.mem (aDegHR P base + v) ≤ x.mem (aScanDegR P base + v) :=
              hs.scanDegR_ge ⟨v, hv_lt⟩
            omega
          · have hin0_old : x.mem (aInH P base + k.val) = 0 := by
              rwa [hinOth9 k.val k.isLt hkh] at hin0_k
            exact hinv.2.2.2.2 k hal_old hin0_old
      have hpot_drop := hpot9 hgt
      have hlim10_val : x10.regs rLim = x.regs rLim - 1 := by wram_simp [x10]
      have hidx10_val : x10.regs rIdx = idx :=
        hrr10 rIdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
      refine ⟨x10, 286, (he_wrap ((e9.seq e10).branch_pos hc_br)).mono (by omega),
        ⟨by wram_simp [x10, b9],
         (hrr10 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide) (by decide)).trans h0,
         (hrr10 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide) (by decide)).trans h1,
         (hrr10 rBeta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide) (by decide)).trans hbt,
         (hrr10 rBetaScan (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide) (by decide)).trans hbs,
         (hrr10 rGamma (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide) (by decide)).trans hg,
         (hrr10 rTmp2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide) (by decide)).trans hxV,
         hlim10, by omega, hmf₀.trans hmf9, hs9, hinv10⟩,
        by
          dsimp only [Φ, x10, Data.set_mem]
          rw [hlim10_val, hidx10_val]
          omega⟩
    · have hnc_br : ¬(Cond.lt rBeta rVal).Holds x8 := by
        rw [Cond.holds_lt,
          hrr8 rBeta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbt,
          hrVal8]
        exact hgt
      have hidx8 : x8.regs rIdx = idx :=
        hrr8 rIdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h1_8 : x8.regs rOne = 1 :=
        (hrr8 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
      let x9 := x8.set rIdx (idx + 1)
      have e9 : ExecWithin w (ram[ rIdx ← rIdx + rOne ] : Code .standard 48) x8 x9 1 :=
        exec_addOne_step hidx8 h1_8 (by wram_omega)
      have hrr9 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rH → i ≠ rU → i ≠ rV →
          i ≠ rIdx → x9.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' h7' => by
        dsimp only [x9, Data.set]
        rw [Function.update_of_ne h7']
        exact hrr8 i h1' h2' h3' h4' h5' h6'
      have hinv9 : overfullLoopInv isLeft P base xV (idx + 1) x.mem := by
        refine ⟨fun q hq k hk => ?_, fun k hal_k hin_k hgt_k => ?_,
          hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩
        · by_cases hq_lt : q < idx
          · exact hinv.1 q hq_lt k hk
          · have hqe : q = idx := by omega
            subst hqe
            have hk_eq : k = hEdge := Fin.ext (by
              have : x.mem ((if isLeft then aAdjHL P base else aAdjHR P base) +
                  xV * P.betaScan + idx) = hEdge.val + 1 := by
                simpa only [Nat.add_assoc] using hadj_eq
              omega)
            subst hk_eq
            rw [← hu_def, ← hv_def]
            omega
        · rcases hinv.2.1 k hal_k hin_k hgt_k with hL | hR | ⟨hend_k, hpos_k⟩
          · exact Or.inl hL
          · exact Or.inr (Or.inl hR)
          · right
            right
            refine ⟨hend_k, ?_⟩
            by_contra hlt_p
            have hpe : x.mem ((if isLeft then aPosHL P base else aPosHR P base) + k.val) = idx := by
              omega
            have hadj_k : x.mem ((if isLeft then aAdjHL P base else aAdjHR P base) +
                (xV * P.betaScan + idx)) = k.val + 1 := by
              cases isLeft
              · have hpv := hs.posHR_valid k hin_k
                simp only [Bool.false_eq_true, ↓reduceIte] at hend_k hpe ⊢
                rw [hend_k, hpe] at hpv
                simpa only [Nat.add_assoc] using hpv.2
              · have hpv := hs.posHL_valid k hin_k
                simp only [↓reduceIte] at hend_k hpe ⊢
                rw [hend_k, hpe] at hpv
                simpa only [Nat.add_assoc] using hpv.2
            have hk_eq : k = hEdge := Fin.ext (by omega)
            subst hk_eq
            rw [← hu_def, ← hv_def] at hgt_k
            omega
      have hlim9 : x9.regs rLim = x.regs rLim :=
        hrr9 rLim (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
      have hidx9 : x9.regs rIdx = idx + 1 := by wram_simp [x9]
      refine ⟨x9, 32, (he_wrap (e9.branch_neg hnc_br)).mono (by omega),
        ⟨by wram_simp [x9, b8],
         (hrr9 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide)).trans h0,
         (hrr9 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide)).trans h1,
         (hrr9 rBeta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide)).trans hbt,
         (hrr9 rBetaScan (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide)).trans hbs,
         (hrr9 rGamma (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide)).trans hg,
         (hrr9 rTmp2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide)).trans hxV,
         by rw [show x9.mem = x.mem from hm8, hlim9, hlim], by omega,
         (show x9.mem = x.mem from hm8).symm ▸ hmf₀,
         (show x9.mem = x.mem from hm8) ▸ hs,
         by
           rw [hidx9, show x9.mem = x.mem from hm8]
           exact hinv9⟩,
        by
          dsimp only [Φ, x9, Data.set_mem]
          rw [hm8, hlim9, hidx9]
          omega⟩
  obtain ⟨y, T, he_loop, ⟨hyb, hy0, hy1, hybt, hybs, hyg, _, hylim, hyle, hymf, hys, hyinv⟩,
      hnc, hΦ⟩ := ExecWithin.loop_potential_retain I Φ hbody
    ⟨hb₀, h0₀, h1₀, hbt₀, hbs₀, hg₀, hxV₀, hlim₀, hle₀, MaintFrame.refl, hs₀, hinv₀⟩
  rw [Cond.holds_lt] at hnc
  have hidx_eq : y.regs rIdx = y.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV) := by
    omega
  refine ⟨y, T, he_loop, hyb, hy0, hy1, hybt, hybs, hyg, hymf, hys,
    { p1_queued := fun h hal hin hgt => by
        rcases hyinv.2.1 h hal hin hgt with hL | hR | ⟨hend, hpos⟩
        · exact Or.inl hL
        · exact Or.inr hR
        · exfalso
          cases isLeft
          · have hpv := hys.posHR_valid h hin
            simp only [Bool.false_eq_true, ↓reduceIte] at hend hpos hidx_eq
            rw [hend] at hpv
            omega
          · have hpv := hys.posHL_valid h hin
            simp only [↓reduceIte] at hend hpos hidx_eq
            rw [hend] at hpv
            omega
      l1_queuedL := hyinv.2.2.1
      l1_queuedR := hyinv.2.2.2.1
      l2_scan := hyinv.2.2.2.2 },
    by
      dsimp only [Φ] at hΦ
      omega⟩

private theorem exec_overfullScanSideCode {isLeft : Bool} {P : Params} {w base : ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hbt : x.regs rBeta = P.beta) (hbs : x.regs rBetaScan = P.betaScan)
    (hg : x.regs rGamma = P.gamma)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hmaint : EDCSMaintInv P base x.mem)
    (hpos : 0 < x.mem (base + if isLeft then sOvLLen else sOvRLen)) :
    ∃ y T, ExecWithin w (overfullScanSideCode isLeft) x y T ∧
      y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBeta = P.beta ∧ y.regs rBetaScan = P.betaScan ∧ y.regs rGamma = P.gamma ∧
      MaintFrame P base x.mem y.mem ∧ SubgraphInv P base y.mem ∧ EDCSMaintInv P base y.mem ∧
      T + 35 + memPotMaint P base y.mem ≤ memPotMaint P base x.mem := by
  have hfk := fits_aHK hw
  obtain ⟨hsB, hfB, hsf, hlen_d, hptrs, hst0, hf1, hf2⟩ :=
    edcs_stackPop_setup true isLeft hw hhdr hs
  obtain ⟨x1, e1, b1, rr1, _, hv_lt, hlen1, hst1, _, fm1'⟩ := exec_popStackCode (w := w)
    (base := base) (flagPtr := if isLeft then pInOvL else pInOvR)
    (stackPtr := if isLeft then pOvStackL else pOvStackR)
    (lenSlot := if isLeft then sOvLLen else sOvRLen) (cap := if isLeft then P.nL else P.nR)
    (sB := if isLeft then aOvStackL P base else aOvStackR P base)
    (fB := if isLeft then aInOvL P base else aInOvR P base) (dst := rTmp2)
    (by decide) hb h0 h1 hpos hsB hfB hsf hlen_d hptrs hst0 hf1 hf2
  have hlen_eq : stackLenSlot true isLeft = if isLeft then sOvLLen else sOvRLen := by
    cases isLeft <;> rfl
  have hflag_eq : stackFlagBase P base true isLeft =
      if isLeft then aInOvL P base else aInOvR P base := by cases isLeft <;> rfl
  have fm1 : ∀ a, a ≠ base + stackLenSlot true isLeft →
      a ≠ stackFlagBase P base true isLeft + x1.regs rTmp2 → x1.mem a = x.mem a := by
    rw [hlen_eq, hflag_eq]
    exact fm1'
  have hmf1 : MaintFrame P base x.mem x1.mem := fun a ha =>
    fm1' a (by cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> wram_omega)
      (by cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
  have hsub1 : SubgraphInv P base x1.mem :=
    subgraphInv_stackPop true isLeft hp hs hv_lt fm1 (hlen_eq.symm ▸ hflag_eq.symm ▸ hst1)
  have hpot1 : memPotMaint P base x1.mem + P.cOv = memPotMaint P base x.mem :=
    memPotMaint_stackPop true isLeft hv_lt (hlen_eq.symm ▸ hpos) (hlen_eq.symm ▸ hlen1) fm1
  have hr1 (i : Fin 48) (h1' : i ≠ rPtr := by decide) (h2' : i ≠ rVal := by decide)
      (h3' : i ≠ rTmp2 := by decide) : x1.regs i = x.regs i := rr1 i h1' h2' h3'
  have hinv1 : overfullLoopInv isLeft P base (x1.regs rTmp2) 0 x1.mem := by
    have hkeep_sc : ∀ a, ((aDegHL P base ≤ a ∧ a < aActL P base) ∨
        (aScStackL P base ≤ a ∧ a < aRightBase P base) ∨
        (aDegHR P base ≤ a ∧ a < aActR P base) ∨
        (aScStackR P base ≤ a ∧ a < aAdjHL P base)) → x1.mem a = x.mem a := fun a ha =>
      fm1 a (by cases isLeft <;> dsimp only [stackLenSlot] <;> wram_omega)
        (by
          cases isLeft <;>
            simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
    refine ⟨fun _ hq => by omega, fun h hal hin hgt => ?_,
      fun u hu => by
        have := u.isLt
        rw [hkeep_sc (aScanDegL P base + u.val) (by wram_omega),
          hkeep_sc (aDegHL P base + u.val) (by wram_omega)] at hu
        exact (hkeep_sc (aInScL P base + u.val) (by wram_omega)).symm ▸ hmaint.l1_queuedL u hu,
      fun w' hw' => by
        have := w'.isLt
        rw [hkeep_sc (aScanDegR P base + w'.val) (by wram_omega),
          hkeep_sc (aDegHR P base + w'.val) (by wram_omega)] at hw'
        exact (hkeep_sc (aInScR P base + w'.val) (by wram_omega)).symm ▸ hmaint.l1_queuedR w' hw',
      edcs_l2_scan_stackPop true isLeft hp hmaint hv_lt fm1⟩
    obtain ⟨hu', hv', hu0, hv0, hp1⟩ :=
      edcs_p1_prep_stackPop true isLeft hp hmaint hv_lt fm1 h hal hin hgt
    set u0 := x.mem (aUEnd P base + h.val)
    set v0 := x.mem (aVEnd P base + h.val)
    cases isLeft <;>
      simp only [stackLenSlot, stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv_lt fm1 ⊢
    · rw [hu', hv']
      rcases hp1 with hL | hR
      · exact Or.inl ((fm1 (aInOvL P base + u0) (by wram_omega) (by wram_omega)).symm ▸ hL)
      · exact if heq : v0 = x1.regs rTmp2 then Or.inr (Or.inr ⟨heq, Nat.zero_le _⟩)
          else Or.inr (Or.inl ((fm1 (aInOvR P base + v0) (by wram_omega) (by omega)).symm ▸ hR))
    · rw [hu', hv']
      rcases hp1 with hL | hR
      · exact if heq : u0 = x1.regs rTmp2 then Or.inr (Or.inr ⟨heq, Nat.zero_le _⟩)
          else Or.inl ((fm1 (aInOvL P base + u0) (by wram_omega) (by omega)).symm ▸ hL)
      · exact Or.inr (Or.inl ((fm1 (aInOvR P base + v0) (by wram_omega) (by wram_omega)).symm ▸ hR))
  have h0_1 : x1.regs rZero = 0 := (hr1 rZero).trans h0
  let x2 := x1.set rIdx 0
  have e2 : ExecWithin w (ram[ rIdx ← rZero ] : Code .standard 48) x1 x2 1 := by
    refine WP.execWithin ?_
    wram_exec [h0_1]
    rfl
  have hhdr1 : HdrInv P base x1.mem := hmf1.hdr hhdr
  have hpdeg : x2.mem (base + if isLeft then pDegHL else pDegHR) =
      if isLeft then aDegHL P base else aDegHR P base := by
    cases isLeft <;> exact hhdr1.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x3, e3, m3, b3, rv3, rr3⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := if isLeft then pDegHL else pDegHR) (idxVal := x1.regs rTmp2)
    (dst := rLim) (idx := rTmp2) (x := x2) (by decide) (by decide) (by wram_simp [x2, b1])
    (by wram_simp [x2]) (fits_hdr hw (by cases isLeft <;> decide)) (by
      rw [hpdeg]
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
  rw [hpdeg] at rv3
  have hdeg_le : x3.regs rLim ≤ P.betaScan := by
    rw [rv3]
    cases isLeft
    · exact hsub1.degHR_le ⟨x1.regs rTmp2, hv_lt⟩
    · exact hsub1.degHL_le ⟨x1.regs rTmp2, hv_lt⟩
  have hr3 (i : Fin 48) (h1' : i ≠ rPtr := by decide) (h2' : i ≠ rLim := by decide)
      (h3' : i ≠ rIdx := by decide) : x3.regs i = x1.regs i := by
    rw [rr3 i h1' h2']
    dsimp only [x2, Data.set]
    exact Function.update_of_ne h3' _ _
  have hidx3 : x3.regs rIdx = 0 := (rr3 rIdx (by decide) (by decide)).trans (by wram_simp [x2])
  obtain ⟨y, T, e4, by_, h0y, h1y, hbty, hbsy, hgy, hmf4, hsy, hmy, hpot4⟩ :=
    exec_overfullScanLoop (isLeft := isLeft) (P := P) (w := w) (base := base) (xV := x1.regs rTmp2)
      hw hv_lt b3 ((hr3 rZero).trans h0_1) ((hr3 rOne).trans ((hr1 rOne).trans h1))
      ((hr3 rBeta).trans ((hr1 rBeta).trans hbt))
      ((hr3 rBetaScan).trans ((hr1 rBetaScan).trans hbs))
      ((hr3 rGamma).trans ((hr1 rGamma).trans hg)) (hr3 rTmp2)
      (m3.symm ▸ rv3) (hidx3.symm ▸ Nat.zero_le _)
      (m3 ▸ hhdr1) (m3 ▸ hmf1.pool hp) (m3 ▸ hsub1) (hidx3.symm ▸ m3 ▸ hinv1)
  rw [m3] at hmf4 hpot4
  dsimp only [x2, Data.set_mem] at hmf4 hpot4
  have hcOv : P.cOv = 80 * P.betaScan + 90 := rfl
  refine ⟨y, 18 + (1 + (5 + T)), ?_, by_, h0y, h1y, hbty, hbsy, hgy, hmf1.trans hmf4, hsy, hmy,
    by omega⟩
  cases isLeft <;> exact e1.seq (e2.seq (e3.seq e4))

/-- Inner loop body of `scanGEdgesSideCode`: walks `DLChain` via `nextPtr` and adds underfull edges
to `H`. -/
private def scanGEdgesBody (nextPtr : ℕ) : Code .standard 48 :=
  .seq (ram[ rH ← rEdge - rOne ])
    (.seq (loadArr rNext nextPtr rH)
      (.seq (loadArr rVal pInH rH)
        (.seq (.branch (.eq rVal rZero)
            (.seq (loadArr rU pUEnd rH)
              (.seq (loadArr rV pVEnd rH)
                (.seq (loadArr rVal pDegHL rU)
                  (.seq (loadArr rVal2 pDegHR rV)
                    (.seq (ram[ rVal ← rVal + rVal2 ])
                      (.branch (.lt rVal rBetaScan)
                        addToHCode
                        (ram[ rVal ← rVal ])))))))
            (ram[ rVal ← rVal ]))
          (ram[ rEdge ← rNext ]))))

/-- Pop one vertex from `scStackL/R`; if `scanDeg - degH > γ`, reset `scanDeg := degH` and scan its
`G`-list. -/
private def scanGEdgesSideCode (isLeft : Bool) : Code .standard 48 :=
  let (flagPtr, stackPtr, lenSlot, scanPtr, degPtr, headPtr, nextPtr) :=
    if isLeft then (pInScL, pScStackL, sScLLen, pScanDegL, pDegHL, pHeadL, pNextL)
    else (pInScR, pScStackR, sScRLen, pScanDegR, pDegHR, pHeadR, pNextR)
  .seq (popStackCode flagPtr stackPtr lenSlot rTmp2)
    (.seq (loadArr rVal scanPtr rTmp2)
      (.seq (loadArr rVal2 degPtr rTmp2)
        (.seq (ram[ rVal ← rVal - rVal2 ])
          (.branch (.lt rGamma rVal)
            (.seq (storeArr scanPtr rTmp2 rVal2)
              (.seq (loadArr rEdge headPtr rTmp2)
                (.loop (.lt rZero rEdge) (scanGEdgesBody nextPtr))))
            (ram[ rVal ← rVal ])))))

private def scanLoopInv (P : Params) (base : ℕ) (suf : List ℕ) (mem : ℕ → ℕ) : Prop :=
  (∀ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 1 → mem (aInH P base + h.val) = 1 →
    P.beta < mem (aDegHL P base + mem (aUEnd P base + h.val)) +
      mem (aDegHR P base + mem (aVEnd P base + h.val)) →
    mem (aInOvL P base + mem (aUEnd P base + h.val)) = 1 ∨
      mem (aInOvR P base + mem (aVEnd P base + h.val)) = 1) ∧
  (∀ u : Fin P.nL, P.gamma < mem (aScanDegL P base + u.val) - mem (aDegHL P base + u.val) →
    mem (aInScL P base + u.val) = 1) ∧
  (∀ v : Fin P.nR, P.gamma < mem (aScanDegR P base + v.val) - mem (aDegHR P base + v.val) →
    mem (aInScR P base + v.val) = 1) ∧
  (∀ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 1 → mem (aInH P base + h.val) = 0 →
    h.val ∉ suf →
    P.betaScan ≤ mem (aScanDegL P base + mem (aUEnd P base + h.val)) +
      mem (aScanDegR P base + mem (aVEnd P base + h.val)))

private theorem exec_scanGEdgesLoop {isLeft : Bool} {P : Params} {w base : ℕ}
    (hw : Fits w (P.wordBound base))
    (suf₀ : List ℕ) {x₀ : Data 48}
    (hnd₀ : suf₀.Nodup)
    (hmem₀ : ∀ h ∈ suf₀, h < P.maxEdges ∧ x₀.mem (aAlive P base + h) = 1)
    (hedge₀ : x₀.regs rEdge = optSucc suf₀.head?)
    (hnext₀ : ∀ i (hi : i < suf₀.length),
      x₀.mem ((if isLeft then aNextL P base else aNextR P base) + suf₀[i]) =
        optSucc suf₀[i + 1]?)
    (hb₀ : x₀.regs rBase = base) (h0₀ : x₀.regs rZero = 0) (h1₀ : x₀.regs rOne = 1)
    (hbt₀ : x₀.regs rBeta = P.beta) (hbs₀ : x₀.regs rBetaScan = P.betaScan)
    (hg₀ : x₀.regs rGamma = P.gamma)
    (hhdr₀ : HdrInv P base x₀.mem) (hp₀ : PoolInv P base x₀.mem) (hs₀ : SubgraphInv P base x₀.mem)
    (hinv₀ : scanLoopInv P base suf₀ x₀.mem) :
    ∃ y T, ExecWithin w
        (.loop (.lt rZero rEdge) (scanGEdgesBody (if isLeft then pNextL else pNextR))) x₀ y T ∧
      y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBeta = P.beta ∧ y.regs rBetaScan = P.betaScan ∧ y.regs rGamma = P.gamma ∧
      MaintFrame P base x₀.mem y.mem ∧ SubgraphInv P base y.mem ∧ EDCSMaintInv P base y.mem ∧
      T + memPotMaint P base y.mem ≤ 40 * suf₀.length + 2 + memPotMaint P base x₀.mem := by
  have hfk := fits_aHK hw
  let I : Data 48 → Prop := fun s =>
    ∃ k ≤ suf₀.length,
      s.regs rEdge = optSucc (suf₀.drop k).head? ∧
      s.regs rBase = base ∧ s.regs rZero = 0 ∧ s.regs rOne = 1 ∧
      s.regs rBeta = P.beta ∧ s.regs rBetaScan = P.betaScan ∧ s.regs rGamma = P.gamma ∧
      MaintFrame P base x₀.mem s.mem ∧ SubgraphInv P base s.mem ∧
      scanLoopInv P base (suf₀.drop k) s.mem
  let Φ : Data 48 → ℕ := fun s =>
    40 * (if s.regs rEdge = 0 then 0 else suf₀.length - suf₀.idxOf (s.regs rEdge - 1)) +
      memPotMaint P base s.mem
  have hΦ_eq : ∀ s k (hk : k ≤ suf₀.length), s.regs rEdge = optSucc (suf₀.drop k).head? →
      Φ s = 40 * (suf₀.length - k) + memPotMaint P base s.mem := by
    intro s k hk he
    dsimp only [Φ]
    by_cases hlt : k < suf₀.length
    · rw [List.drop_eq_getElem_cons hlt, List.head?_cons, optSucc] at he
      simp only [show s.regs rEdge ≠ 0 by omega, ↓reduceIte]
      rw [show s.regs rEdge - 1 = suf₀[k] by omega, hnd₀.idxOf_getElem k hlt]
    · have heq : k = suf₀.length := by omega
      subst heq
      rw [List.drop_length, List.head?_nil, optSucc] at he
      simp only [he, ↓reduceIte, Nat.sub_self]
  have hdrop_zero : ∀ k ≤ suf₀.length, optSucc (suf₀.drop k).head? = 0 ↔ k = suf₀.length := by
    intro k hk
    by_cases hlt : k < suf₀.length
    · rw [List.drop_eq_getElem_cons hlt, List.head?_cons, optSucc]
      omega
    · have heq : k = suf₀.length := by omega
      subst heq
      simp [optSucc]
  have hbody : ∀ x, I x → (Cond.lt rZero rEdge).Holds x →
      ∃ y T, ExecWithin w (scanGEdgesBody (if isLeft then pNextL else pNextR)) x y T ∧
        I y ∧ T + 2 + Φ y ≤ Φ x := by
    intro x ⟨k, hk_le, hedge, hb, h0, h1, hbt, hbs, hg, hmf₀, hs, hinv⟩ hc_loop
    have hhdr : HdrInv P base x.mem := hmf₀.hdr hhdr₀
    have hp : PoolInv P base x.mem := hmf₀.pool hp₀
    rw [Cond.holds_lt, h0] at hc_loop
    have hk_lt : k < suf₀.length := lt_of_le_of_ne hk_le fun heq => by
      have := (hdrop_zero k hk_le).mpr heq
      omega
    set h := suf₀[k]
    set rest := suf₀.drop (k + 1)
    have hdrop : suf₀.drop k = h :: rest := List.drop_eq_getElem_cons hk_lt
    rw [hdrop] at hedge hinv
    have hh_lt : h < P.maxEdges := (hmem₀ h (List.getElem_mem hk_lt)).1
    have hal_h : x.mem (aAlive P base + h) = 1 :=
      (hmf₀ _ (by wram_omega)).trans (hmem₀ h (List.getElem_mem hk_lt)).2
    have hnext_h : x.mem ((if isLeft then aNextL P base else aNextR P base) + h) =
        optSucc rest.head? := by
      rw [hmf₀ _ (by cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> wram_omega),
        hnext₀ k hk_lt, List.head?_drop]
    have hedge' : x.regs rEdge = h + 1 := by simpa [optSucc] using hedge
    let x1 := x.set rH h
    have e1 : ExecWithin w (ram[ rH ← rEdge - rOne ] : Code .standard 48) x x1 1 :=
      exec_subOne_step hedge' h1 (by wram_omega)
    have hpN : x1.mem (base + if isLeft then pNextL else pNextR) =
        if isLeft then aNextL P base else aNextR P base := by
      cases isLeft <;> exact hhdr.ptr_eq (by decide) (by decide) rfl
    obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadArr_step (w := w) (base := base)
      (ptrSlot := if isLeft then pNextL else pNextR) (idxVal := h) (dst := rNext) (idx := rH)
      (x := x1) (by decide) (by decide) (by wram_simp [x1, hb]) (by wram_simp [x1])
      (fits_hdr hw (by cases isLeft <;> decide)) (by
        rw [hpN]
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> wram_omega)
    rw [hpN] at rv2
    dsimp only [x1, Data.set_mem] at rv2
    rw [hnext_h] at rv2
    have hpinH2 : x2.mem (base + pInH) = aInH P base := m2 ▸ hhdr.ptr_eq (by decide) (by decide) rfl
    obtain ⟨x3, e3, m3, b3, rv3, rr3⟩ := exec_loadArr_step (w := w) (base := base)
      (ptrSlot := pInH) (idxVal := h) (dst := rVal) (idx := rH) (x := x2)
      (by decide) (by decide) b2 ((rr2 rH (by decide) (by decide)).trans (by wram_simp [x1]))
      (fits_hdr hw (by decide)) (hpinH2.symm ▸ by wram_omega)
    rw [hpinH2, m2] at rv3
    dsimp only [x1, Data.set_mem] at rv3
    have hm3 : x3.mem = x.mem := m3.trans m2
    have hrr3 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rH → i ≠ rNext → x3.regs i = x.regs i :=
      fun i h1' h2' h3' h4' => by
        rw [rr3 i h1' h2', rr2 i h1' h4']
        dsimp only [x1, Data.set]
        rw [Function.update_of_ne h3']
    have hrNext3 : x3.regs rNext = optSucc rest.head? :=
      (rr3 rNext (by decide) (by decide)).trans rv2
    have h0_3 : x3.regs rZero = 0 :=
      (hrr3 rZero (by decide) (by decide) (by decide) (by decide)).trans h0
    have hstep : ∃ x4 T4, ExecWithin w
        (.branch (.eq rVal rZero)
          (.seq (loadArr rU pUEnd rH) (.seq (loadArr rV pVEnd rH)
            (.seq (loadArr rVal pDegHL rU) (.seq (loadArr rVal2 pDegHR rV)
              (.seq (ram[ rVal ← rVal + rVal2 ])
                (.branch (.lt rVal rBetaScan) addToHCode (ram[ rVal ← rVal ])))))))
          (ram[ rVal ← rVal ])) x3 x4 T4 ∧
        (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 →
          i ≠ rU → i ≠ rV → x4.regs i = x3.regs i) ∧
        MaintFrame P base x.mem x4.mem ∧ SubgraphInv P base x4.mem ∧
        scanLoopInv P base rest x4.mem ∧
        T4 + memPotMaint P base x4.mem ≤ 26 + memPotMaint P base x.mem := by
      rcases hs.inH_bool ⟨h, hh_lt⟩ with hin0 | hin1
      · dsimp only at hin0
        have hc_eq : (Cond.eq rVal rZero).Holds x3 := by rw [Cond.holds_eq, rv3, hin0, h0_3]
        set u := x.mem (aUEnd P base + h) with hu_def
        set v := x.mem (aVEnd P base + h) with hv_def
        have hu_lt : u < P.nL := (hp.ends_lt ⟨h, hh_lt⟩ hal_h).1
        have hv_lt : v < P.nR := (hp.ends_lt ⟨h, hh_lt⟩ hal_h).2
        have hh3 : x3.regs rH = h :=
          (rr3 rH (by decide) (by decide)).trans ((rr2 rH (by decide) (by decide)).trans
            (by wram_simp [x1]))
        obtain ⟨x8, he_wrap, hm8', b8, hu8, hv8, hrVal8, hrr8⟩ :=
          exec_loadDegSum_step hw (x := x3) b3 hh3
            (hm3 ▸ hhdr) (hm3 ▸ hp) (hm3 ▸ hs) hh_lt (hm3 ▸ hal_h)
        have hm8 : x8.mem = x.mem := hm8'.trans hm3
        rw [hm3] at hu8 hv8 hrVal8
        change x8.regs rU = u at hu8
        change x8.regs rV = v at hv8
        have hbs8 : x8.regs rBetaScan = P.betaScan :=
          (hrr8 rBetaScan (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hrr3 rBetaScan (by decide) (by decide) (by decide) (by decide)).trans hbs)
        by_cases hlt : x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v) < P.betaScan
        · have hc_lt : (Cond.lt rVal rBetaScan).Holds x8 := by
            rw [Cond.holds_lt, hbs8, hrVal8]
            exact hlt
          obtain ⟨x9, e9, _, rr9, hmf9, hs9, hin1_9, hinOth9, hdu9, hdv9, hdLO9, hdRO9,
              hscL9, hscR9, hovLu9, hovRv9, hovLm9, hovRm9, hscLm9, hscRm9, hpot9⟩ :=
            exec_addToHCode hw (x := x8) b8
              ((hrr8 rZero (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_3)
              ((hrr8 rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hrr3 rOne (by decide) (by decide) (by decide) (by decide)).trans h1))
              ((hrr8 rH (by decide) (by decide) (by decide) (by decide) (by decide)).trans hh3)
              hu8 hv8 hbs8
              (hm8 ▸ hhdr) (hm8 ▸ hp) (hm8 ▸ hs) hh_lt (hm8 ▸ hal_h) (hm8 ▸ hin0)
              (hm8 ▸ rfl) (hm8 ▸ rfl) (hm8 ▸ by omega) (hm8 ▸ by omega)
          rw [hm8] at hmf9 hinOth9 hdu9 hdv9 hdLO9 hdRO9 hscL9 hscR9 hovLm9 hovRm9
          rw [hm8] at hscLm9 hscRm9 hpot9
          have hkeep9 : ∀ q : Fin P.maxEdges, x9.mem (aAlive P base + q.val) = 1 →
              x9.mem (aUEnd P base + q.val) = x.mem (aUEnd P base + q.val) ∧
              x9.mem (aVEnd P base + q.val) = x.mem (aVEnd P base + q.val) ∧
              x.mem (aAlive P base + q.val) = 1 := fun q hal_q =>
            have := q.isLt
            ⟨hmf9 _ (by wram_omega), hmf9 _ (by wram_omega),
              (hmf9 _ (by wram_omega)).symm.trans hal_q⟩
          have hinv9 : scanLoopInv P base rest x9.mem := by
            refine ⟨fun q hal_q hin_q hgt_q => ?_, fun u' hu' => ?_, fun v' hv' => ?_,
              fun q hal_q hin0_q hnot => ?_⟩
            · obtain ⟨hku, hkv, hal_old⟩ := hkeep9 q hal_q
              rw [hku, hkv] at hgt_q ⊢
              by_cases hku_eq : x.mem (aUEnd P base + q.val) = u
              · exact Or.inl (hku_eq ▸ hovLu9)
              · by_cases hkv_eq : x.mem (aVEnd P base + q.val) = v
                · exact Or.inr (hkv_eq ▸ hovRv9)
                · have hkh : q.val ≠ h := fun heq => hku_eq (by rw [heq])
                  have hin_old : x.mem (aInH P base + q.val) = 1 := by
                    rwa [hinOth9 q.val q.isLt hkh] at hin_q
                  rw [hdLO9 _ (hp.ends_lt q hal_old).1 hku_eq,
                    hdRO9 _ (hp.ends_lt q hal_old).2 hkv_eq] at hgt_q
                  rcases hinv.1 q hal_old hin_old hgt_q with hL | hR
                  · exact Or.inl (hovLm9 _ (hp.ends_lt q hal_old).1 hL)
                  · exact Or.inr (hovRm9 _ (hp.ends_lt q hal_old).2 hR)
            · rw [hscLm9 u'.val u'.isLt]
              exact hinv.2.1 u' (lt_of_lt_of_le hu' (hscL9 u'.val u'.isLt).2)
            · rw [hscRm9 v'.val v'.isLt]
              exact hinv.2.2.1 v' (lt_of_lt_of_le hv' (hscR9 v'.val v'.isLt).2)
            · obtain ⟨hku, hkv, hal_old⟩ := hkeep9 q hal_q
              have hkh : q.val ≠ h := fun heq => by
                rw [heq, hin1_9] at hin0_q
                omega
              have hin0_old : x.mem (aInH P base + q.val) = 0 := by
                rwa [hinOth9 q.val q.isLt hkh] at hin0_q
              rw [hku, hkv]
              exact le_trans (hinv.2.2.2 q hal_old hin0_old (by simp [hkh, hnot]))
                (Nat.add_le_add (hscL9 _ (hp.ends_lt q hal_old).1).1
                  (hscR9 _ (hp.ends_lt q hal_old).2).1)
          have hpot9' := hpot9 hlt
          exact ⟨x9, 223, ((he_wrap (e9.branch_pos hc_lt)).branch_pos hc_eq).mono (by omega),
            fun i h1' h2' h3' h4' h5' h6' =>
              (rr9 i h1' h2' h3' h4').trans (hrr8 i h1' h2' h3' h5' h6'),
            hmf9, hs9, hinv9, by omega⟩
        · have hnc_lt : ¬(Cond.lt rVal rBetaScan).Holds x8 := by
            rw [Cond.holds_lt, hbs8, hrVal8]
            exact hlt
          have hinv8 : scanLoopInv P base rest x.mem :=
            ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun q hal_q hin0_q hnot => by
              by_cases hkh : q.val = h
              · rw [hkh, ← hu_def, ← hv_def]
                have hL := hs.scanDegL_ge ⟨u, hu_lt⟩
                have hR := hs.scanDegR_ge ⟨v, hv_lt⟩
                dsimp only at hL hR
                omega
              · exact hinv.2.2.2 q hal_q hin0_q (by simp [hkh, hnot])⟩
          exact ⟨x8, 25,
            ((he_wrap ((exec_nop_step (w := w) rVal x8).branch_neg hnc_lt)).branch_pos hc_eq).mono
              (by omega),
            fun i h1' h2' h3' _ h5' h6' => hrr8 i h1' h2' h3' h5' h6',
            hm8.symm ▸ MaintFrame.refl, hm8 ▸ hs, hm8 ▸ hinv8, hm8 ▸ by omega⟩
      · dsimp only at hin1
        have hnc_eq : ¬(Cond.eq rVal rZero).Holds x3 := by
          rw [Cond.holds_eq, rv3, hin1, h0_3]
          omega
        have hinv3 : scanLoopInv P base rest x.mem :=
          ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun q hal_q hin0_q hnot =>
            hinv.2.2.2 q hal_q hin0_q (by
              simp only [List.mem_cons, not_or]
              refine ⟨fun heq => ?_, hnot⟩
              rw [heq, hin1] at hin0_q
              omega)⟩
        exact ⟨x3, 3, ((exec_nop_step (w := w) rVal x3).branch_neg hnc_eq).mono (by omega),
          fun _ _ _ _ _ _ _ => rfl, hm3.symm ▸ MaintFrame.refl, hm3 ▸ hs, hm3 ▸ hinv3,
          hm3 ▸ by omega⟩
    obtain ⟨x4, T4, e4, hrr4, hmf4, hs4, hinv4, hpot4⟩ := hstep
    have hrNext4 : x4.regs rNext = optSucc rest.head? :=
      (hrr4 rNext (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hrNext3
    let x5 := x4.set rEdge (optSucc rest.head?)
    have e5 : ExecWithin w (ram[ rEdge ← rNext ] : Code .standard 48) x4 x5 1 := by
      refine WP.execWithin ?_
      wram_exec [hrNext4]
      rfl
    have hr5 (i : Fin 48) (h1' : i ≠ rPtr := by decide) (h2' : i ≠ rVal := by decide)
        (h3' : i ≠ rVal2 := by decide) (h4' : i ≠ rVal3 := by decide)
        (h5' : i ≠ rU := by decide) (h6' : i ≠ rV := by decide) (h7' : i ≠ rH := by decide)
        (h8' : i ≠ rNext := by decide) (h9' : i ≠ rEdge := by decide) :
        x5.regs i = x.regs i := by
      dsimp only [x5, Data.set]
      rw [Function.update_of_ne h9', hrr4 i h1' h2' h3' h4' h5' h6', hrr3 i h1' h2' h7' h8']
    have hedge5 : x5.regs rEdge = optSucc (suf₀.drop (k + 1)).head? := by wram_simp [x5, rest]
    have hΦx := hΦ_eq x k hk_le (hdrop.symm ▸ hedge)
    have hΦ5 := hΦ_eq x5 (k + 1) hk_lt hedge5
    exact ⟨x5, 12 + T4, (e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono (by omega),
      ⟨k + 1, hk_lt, hedge5, (hr5 rBase).trans hb, (hr5 rZero).trans h0, (hr5 rOne).trans h1,
       (hr5 rBeta).trans hbt, (hr5 rBetaScan).trans hbs, (hr5 rGamma).trans hg,
       hmf₀.trans hmf4, hs4, hinv4⟩,
      by
        have hm5 : x5.mem = x4.mem := rfl
        rw [hm5] at hΦ5
        omega⟩
  obtain ⟨y, T, he_loop, ⟨k, hk_le, hyedge, hyb, hy0, hy1, hybt, hybs, hyg, hymf, hys, hyinv⟩,
      hnc, hΦ⟩ := ExecWithin.loop_potential_retain I Φ hbody
    ⟨0, Nat.zero_le _, by simpa using hedge₀, hb₀, h0₀, h1₀, hbt₀, hbs₀, hg₀,
      MaintFrame.refl, hs₀, by simpa using hinv₀⟩
  rw [Cond.holds_lt, hy0] at hnc
  have hk_eq : k = suf₀.length := (hdrop_zero k hk_le).mp (by omega)
  subst hk_eq
  have hΦ₀ : Φ x₀ = 40 * suf₀.length + memPotMaint P base x₀.mem := by
    simpa using hΦ_eq x₀ 0 (Nat.zero_le _) (by simpa using hedge₀)
  have hΦy : Φ y = memPotMaint P base y.mem := by
    simpa using hΦ_eq y suf₀.length (le_refl _) hyedge
  exact ⟨y, T, he_loop, hyb, hy0, hy1, hybt, hybs, hyg, hymf, hys,
    { p1_queued := hyinv.1
      l1_queuedL := hyinv.2.1
      l1_queuedR := hyinv.2.2.1
      l2_scan := fun h hal hin => hyinv.2.2.2 h hal hin (List.drop_length ▸ List.not_mem_nil) },
    by omega⟩

private theorem exec_scanGEdgesSideCode {isLeft : Bool} {P : Params} {w base : ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hbt : x.regs rBeta = P.beta) (hbs : x.regs rBetaScan = P.betaScan)
    (hg : x.regs rGamma = P.gamma)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hmaint : EDCSMaintInv P base x.mem)
    (hpos : 0 < x.mem (base + if isLeft then sScLLen else sScRLen)) :
    ∃ y T, ExecWithin w (scanGEdgesSideCode isLeft) x y T ∧
      y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBeta = P.beta ∧ y.regs rBetaScan = P.betaScan ∧ y.regs rGamma = P.gamma ∧
      MaintFrame P base x.mem y.mem ∧ SubgraphInv P base y.mem ∧ EDCSMaintInv P base y.mem ∧
      T + 35 + memPotMaint P base y.mem ≤ memPotMaint P base x.mem := by
  have hfk := fits_aHK hw
  have hbeta := P.hBeta
  obtain ⟨hsB, hfB, hsf, hlen_d, hptrs, hst0, hf1, hf2⟩ :=
    edcs_stackPop_setup false isLeft hw hhdr hs
  obtain ⟨x1, e1, b1, rr1, _, hv_lt, hlen1, hst1, _, fm1'⟩ := exec_popStackCode (w := w)
    (base := base) (flagPtr := if isLeft then pInScL else pInScR)
    (stackPtr := if isLeft then pScStackL else pScStackR)
    (lenSlot := if isLeft then sScLLen else sScRLen) (cap := if isLeft then P.nL else P.nR)
    (sB := if isLeft then aScStackL P base else aScStackR P base)
    (fB := if isLeft then aInScL P base else aInScR P base) (dst := rTmp2)
    (by decide) hb h0 h1 hpos hsB hfB hsf hlen_d hptrs hst0 hf1 hf2
  have hlen_eq : stackLenSlot false isLeft = if isLeft then sScLLen else sScRLen := by
    cases isLeft <;> rfl
  have hflag_eq : stackFlagBase P base false isLeft =
      if isLeft then aInScL P base else aInScR P base := by cases isLeft <;> rfl
  have fm1 : ∀ a, a ≠ base + stackLenSlot false isLeft →
      a ≠ stackFlagBase P base false isLeft + x1.regs rTmp2 → x1.mem a = x.mem a := by
    rw [hlen_eq, hflag_eq]
    exact fm1'
  have hmf1 : MaintFrame P base x.mem x1.mem := fun a ha =>
    fm1' a (by cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> wram_omega)
      (by cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
  have hsub1 : SubgraphInv P base x1.mem :=
    subgraphInv_stackPop false isLeft hp hs hv_lt fm1 (hlen_eq.symm ▸ hflag_eq.symm ▸ hst1)
  have hpot1 : memPotMaint P base x1.mem + 80 = memPotMaint P base x.mem :=
    memPotMaint_stackPop false isLeft hv_lt (hlen_eq.symm ▸ hpos) (hlen_eq.symm ▸ hlen1) fm1
  set xV := x1.regs rTmp2 with hxV_def
  have hkeep1 : ∀ a, ((aDegHL P base ≤ a ∧ a < aOvStackL P base) ∨
      (aInOvL P base ≤ a ∧ a < aScStackL P base) ∨
      (aDegHR P base ≤ a ∧ a < aOvStackR P base) ∨
      (aInOvR P base ≤ a ∧ a < aScStackR P base)) → x1.mem a = x.mem a := fun a ha =>
    fm1 a (by cases isLeft <;> dsimp only [stackLenSlot] <;> wram_omega)
      (by
        cases isLeft <;>
          simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
  have hl1_side (sideLeft : Bool) (u : Fin (if sideLeft then P.nL else P.nR))
      (hne : isLeft = sideLeft → u.val ≠ xV)
      (hu : P.gamma < x1.mem ((if sideLeft then aScanDegL P base else aScanDegR P base) + u.val) -
        x1.mem ((if sideLeft then aDegHL P base else aDegHR P base) + u.val)) :
      x1.mem ((if sideLeft then aInScL P base else aInScR P base) + u.val) = 1 := by
    have hu_lt := u.isLt
    rw [hkeep1 _ (by
        cases sideLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu_lt ⊢ <;> wram_omega),
      hkeep1 _ (by
        cases sideLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu_lt ⊢ <;> wram_omega)]
      at hu
    rw [fm1 _
      (by
        cases isLeft <;> cases sideLeft <;>
          simp only [stackLenSlot, Bool.false_eq_true, ↓reduceIte] at hu_lt ⊢ <;> wram_omega)
      (by
        cases isLeft <;> cases sideLeft <;>
          simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv_lt hu_lt ⊢
        · exact fun hc => hne rfl (Nat.add_left_cancel hc)
        · wram_omega
        · wram_omega
        · exact fun hc => hne rfl (Nat.add_left_cancel hc))]
    cases sideLeft
    · exact hmaint.l1_queuedR u hu
    · exact hmaint.l1_queuedL u hu
  have hl1L := hl1_side true
  have hl1R := hl1_side false
  have hp1 : ∀ h : Fin P.maxEdges, x1.mem (aAlive P base + h.val) = 1 →
      x1.mem (aInH P base + h.val) = 1 →
      P.beta < x1.mem (aDegHL P base + x1.mem (aUEnd P base + h.val)) +
        x1.mem (aDegHR P base + x1.mem (aVEnd P base + h.val)) →
      x1.mem (aInOvL P base + x1.mem (aUEnd P base + h.val)) = 1 ∨
        x1.mem (aInOvR P base + x1.mem (aVEnd P base + h.val)) = 1 := by
    intro h hal hin hgt
    obtain ⟨hu', hv', hu0, hv0, hdisj⟩ :=
      edcs_p1_prep_stackPop false isLeft hp hmaint hv_lt fm1 h hal hin hgt
    rw [hu', hv', hkeep1 (aInOvL P base + _) (by wram_omega),
      hkeep1 (aInOvR P base + _) (by wram_omega)]
    exact hdisj
  have hl2 := edcs_l2_scan_stackPop false isLeft hp hmaint hv_lt fm1
  have hhdr1 : HdrInv P base x1.mem := hmf1.hdr hhdr
  have hp1_pool : PoolInv P base x1.mem := hmf1.pool hp
  have hpsc1 : x1.mem (base + if isLeft then pScanDegL else pScanDegR) =
      if isLeft then aScanDegL P base else aScanDegR P base := by
    cases isLeft <;> exact hhdr1.ptr_eq (by decide) (by decide) rfl
  have hpd1 : x1.mem (base + if isLeft then pDegHL else pDegHR) =
      if isLeft then aDegHL P base else aDegHR P base := by
    cases isLeft <;> exact hhdr1.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := if isLeft then pScanDegL else pScanDegR) (idxVal := xV) (dst := rVal) (idx := rTmp2)
    (x := x1) (by decide) (by decide) b1 rfl (fits_hdr hw (by cases isLeft <;> decide)) (by
      rw [hpsc1]
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
  rw [hpsc1] at rv2
  obtain ⟨x3, e3, m3, b3, rv3, rr3⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := if isLeft then pDegHL else pDegHR) (idxVal := xV) (dst := rVal2) (idx := rTmp2)
    (x := x2) (by decide) (by decide) b2 ((rr2 rTmp2 (by decide) (by decide)).trans rfl)
    (fits_hdr hw (by cases isLeft <;> decide)) (by
      rw [m2, hpd1]
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
  rw [m2, hpd1] at rv3
  have hm3 : x3.mem = x1.mem := m3.trans m2
  have hrv2_3 :
      x3.regs rVal = x1.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + xV) :=
    (rr3 rVal (by decide) (by decide)).trans rv2
  have hsc_le :
      x1.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + xV) ≤ P.betaScan := by
    cases isLeft
    · exact hsub1.scanDegR_le ⟨xV, hv_lt⟩
    · exact hsub1.scanDegL_le ⟨xV, hv_lt⟩
  let x4 := x3.set rVal (x1.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + xV) -
    x1.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV))
  have e4 : ExecWithin w (ram[ rVal ← rVal - rVal2 ] : Code .standard 48) x3 x4 1 := by
    refine WP.execWithin ?_
    have hf : Fits w (x1.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + xV) -
        x1.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV)) := by wram_omega
    wram_exec [hrv2_3, rv3, hf]
    rfl
  have hrr4 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → x4.regs i = x1.regs i :=
    fun i h1' h2' h3' => by
      dsimp only [x4, Data.set]
      rw [Function.update_of_ne h2']
      exact (rr3 i h1' h3').trans (rr2 i h1' h2')
  have hg4 : x4.regs rGamma = P.gamma :=
    (hrr4 rGamma (by decide) (by decide) (by decide)).trans
      ((rr1 rGamma (by decide) (by decide) (by decide)).trans hg)
  by_cases hgt : P.gamma < x1.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + xV) -
      x1.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV)
  · have hc_gt : (Cond.lt rGamma rVal).Holds x4 := by
      rw [Cond.holds_lt, hg4]
      simpa [x4] using hgt
    obtain ⟨x5, e5, b5, rr5, msc5, fm5⟩ := exec_storeArr_step (w := w) (base := base)
      (ptrSlot := if isLeft then pScanDegL else pScanDegR) (idxVal := xV)
      (val := x1.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV))
      (idx := rTmp2) (src := rVal2) (x := x4) (by decide) (by decide) (by wram_simp [x4, b3])
      ((hrr4 rTmp2 (by decide) (by decide) (by decide)).trans rfl)
      (by
        dsimp only [x4, Data.set]
        rw [Function.update_of_ne (show rVal2 ≠ rVal by decide)]
        exact rv3)
      (fits_hdr hw (by cases isLeft <;> decide))
      (by
        rw [show x4.mem = x1.mem from hm3, hpsc1]
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
    rw [show x4.mem = x1.mem from hm3, hpsc1] at msc5 fm5
    have hmf5 : MaintFrame P base x1.mem x5.mem := fun a ha =>
      fm5 a (by
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
    have hhdr5 := hmf5.hdr hhdr1
    have hphead5 : x5.mem (base + if isLeft then pHeadL else pHeadR) =
        if isLeft then aHeadL P base else aHeadR P base := by
      cases isLeft <;> exact hhdr5.ptr_eq (by decide) (by decide) rfl
    obtain ⟨x6, e6, m6, b6, rv6, rr6⟩ := exec_loadArr_step (w := w) (base := base)
      (ptrSlot := if isLeft then pHeadL else pHeadR) (idxVal := xV) (dst := rEdge) (idx := rTmp2)
      (x := x5) (by decide) (by decide) b5
      ((rr5 rTmp2 (by decide)).trans ((hrr4 rTmp2 (by decide) (by decide) (by decide)).trans rfl))
      (fits_hdr hw (by cases isLeft <;> decide)) (by
        rw [hphead5]
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
    rw [hphead5] at rv6
    have hm6 : x6.mem = x5.mem := m6
    obtain ⟨xs, hch, hmem_xs, hlen_xs⟩ : ∃ xs : List ℕ,
        DLChain (x5.mem ((if isLeft then aHeadL P base else aHeadR P base) + xV))
          (fun k => x5.mem ((if isLeft then aPrevL P base else aPrevR P base) + k))
          (fun k => x5.mem ((if isLeft then aNextL P base else aNextR P base) + k)) xs ∧
        (∀ k, k ∈ xs ↔ ∃ h : Fin P.maxEdges, h.val = k ∧ x5.mem (aAlive P base + h.val) = 1 ∧
          x5.mem ((if isLeft then aUEnd P base else aVEnd P base) + h.val) = xV) ∧
        xs.length ≤ P.maxSide := by
      have hp5 := hmf5.pool hp1_pool
      cases isLeft
      · obtain ⟨xs, hch, hm⟩ := hp5.listR ⟨xV, hv_lt⟩
        have hlen := hch.length_le_of_inj (cap := P.nL) (f := fun k => x5.mem (aUEnd P base + k))
          (fun k hk => by
            obtain ⟨h, rfl, hal, _⟩ := (hm k).mp hk
            exact (hp5.ends_lt h hal).1)
          (fun a ha b hb heq => by
            obtain ⟨ha', rfl, hala, hva⟩ := (hm a).mp ha
            obtain ⟨hb', rfl, halb, hvb⟩ := (hm b).mp hb
            exact congrArg Fin.val (hp5.simple ha' hb' hala halb heq (hva.trans hvb.symm)))
        exact ⟨xs, hch, hm, le_trans hlen (le_max_left _ _)⟩
      · obtain ⟨xs, hch, hm⟩ := hp5.listL ⟨xV, hv_lt⟩
        have hlen := hch.length_le_of_inj (cap := P.nR) (f := fun k => x5.mem (aVEnd P base + k))
          (fun k hk => by
            obtain ⟨h, rfl, hal, _⟩ := (hm k).mp hk
            exact (hp5.ends_lt h hal).2)
          (fun a ha b hb heq => by
            obtain ⟨ha', rfl, hala, hua⟩ := (hm a).mp ha
            obtain ⟨hb', rfl, halb, hub⟩ := (hm b).mp hb
            exact congrArg Fin.val (hp5.simple ha' hb' hala halb (hua.trans hub.symm) heq))
        exact ⟨xs, hch, hm, le_trans hlen (le_max_right _ _)⟩
    have hfm5_out : ∀ a, (a < aScanDegL P base ∨ (aActL P base ≤ a ∧ a < aScanDegR P base) ∨
        aActR P base ≤ a) → x5.mem a = x1.mem a := fun a ha =>
      fm5 a (by
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
    have adj_reset_scan : ∀ {cap : ℕ} {aj p d sc sc' e ih : ℕ → ℕ},
        AdjSideInv cap P.maxEdges P.betaScan aj p d sc e ih →
        sc' xV = d xV → (∀ u < cap, u ≠ xV → sc' u = sc u) →
        AdjSideInv cap P.maxEdges P.betaScan aj p d sc' e ih := fun hA hmsc hne =>
      { deg_le := hA.deg_le
        scan_ge := fun u hu => by
          by_cases h' : u = xV
          · subst h'
            rw [hmsc]
          · rw [hne u hu h']
            exact hA.scan_ge u hu
        scan_le := fun u hu => by
          by_cases h' : u = xV
          · subst h'
            rw [hmsc]
            exact hA.deg_le xV hu
          · rw [hne u hu h']
            exact hA.scan_le u hu
        adj_valid := hA.adj_valid
        pos_valid := hA.pos_valid }
    have _ := hsub1.ovLLen_le
    have _ := hsub1.ovRLen_le
    have _ := hsub1.scLLen_le
    have _ := hsub1.scRLen_le
    have hsub5 : SubgraphInv P base x5.mem := by
      obtain ⟨hinB, hinA, hnumE⟩ := subgraphInv_edge_eq hsub1 (hfm5_out _ (by wram_omega))
        (fun _ _ => hfm5_out _ (by wram_omega)) (fun _ _ => hfm5_out _ (by wram_omega))
      refine SubgraphInv.of_parts hinB hinA hnumE
        ?_ ?_
        (hsub1.actLeft.of_eq (hfm5_out _ (by wram_omega))
          (fun _ hi => hfm5_out _ (by wram_omega)) (fun _ hi => hfm5_out _ (by wram_omega))
          (fun _ hi => hfm5_out _ (by wram_omega)))
        (hsub1.actRight.of_eq (hfm5_out _ (by wram_omega))
          (fun _ hi => hfm5_out _ (by wram_omega)) (fun _ hi => hfm5_out _ (by wram_omega))
          (fun _ hi => hfm5_out _ (by wram_omega)))
        (hsub1.ovLStack.of_eq (hfm5_out _ (by wram_omega))
          (fun _ hi => hfm5_out _ (by wram_omega)) (fun _ hi => hfm5_out _ (by wram_omega)))
        (hsub1.ovRStack.of_eq (hfm5_out _ (by wram_omega))
          (fun _ hi => hfm5_out _ (by wram_omega)) (fun _ hi => hfm5_out _ (by wram_omega)))
        (hsub1.scLStack.of_eq (hfm5_out _ (by wram_omega))
          (fun _ hi => hfm5_out _ (by wram_omega)) (fun _ hi => hfm5_out _ (by wram_omega)))
        (hsub1.scRStack.of_eq (hfm5_out _ (by wram_omega))
          (fun _ hi => hfm5_out _ (by wram_omega)) (fun _ hi => hfm5_out _ (by wram_omega)))
      · have hL := (hsub1.adjLeft hp1_pool).of_eq (fun _ hi => hfm5_out _ (by wram_omega))
          (fun _ hi => hfm5_out _ (by wram_omega)) (fun _ hi => hfm5_out _ (by wram_omega))
          (fun _ _ => rfl) (fun _ hi => hfm5_out _ (by wram_omega))
          (fun _ hi => hfm5_out _ (by wram_omega))
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at fm5 hv_lt
          exact hL.of_eq (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun u hu => fm5 (aScanDegL P base + u) (by wram_omega))
            (fun _ _ => rfl) (fun _ _ => rfl)
        · simp only [↓reduceIte] at fm5 msc5 hv_lt
          exact adj_reset_scan hL
            (msc5.trans (hfm5_out (aDegHL P base + xV) (by wram_omega)).symm)
            (fun u _ hne => fm5 (aScanDegL P base + u) (by omega))
      · have hR := (hsub1.adjRight hp1_pool).of_eq (fun _ hi => hfm5_out _ (by wram_omega))
          (fun _ hi => hfm5_out _ (by wram_omega)) (fun _ hi => hfm5_out _ (by wram_omega))
          (fun _ _ => rfl) (fun _ hi => hfm5_out _ (by wram_omega))
          (fun _ hi => hfm5_out _ (by wram_omega))
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at fm5 msc5 hv_lt
          exact adj_reset_scan hR
            (msc5.trans (hfm5_out (aDegHR P base + xV) (by wram_omega)).symm)
            (fun v _ hne => fm5 (aScanDegR P base + v) (by omega))
        · simp only [↓reduceIte] at fm5 hv_lt
          exact hR.of_eq (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun v hv => fm5 (aScanDegR P base + v) (by wram_omega))
            (fun _ _ => rfl) (fun _ _ => rfl)
    have hinv5 : scanLoopInv P base xs x5.mem := by
      have hkeep_edge : ∀ h : Fin P.maxEdges, x5.mem (aAlive P base + h.val) = 1 →
          x1.mem (aAlive P base + h.val) = 1 ∧
          x5.mem (aUEnd P base + h.val) = x1.mem (aUEnd P base + h.val) ∧
          x5.mem (aVEnd P base + h.val) = x1.mem (aVEnd P base + h.val) ∧
          x1.mem (aUEnd P base + h.val) < P.nL ∧ x1.mem (aVEnd P base + h.val) < P.nR := by
        intro h hal
        have := h.isLt
        have hal' : x1.mem (aAlive P base + h.val) = 1 :=
          (hfm5_out _ (by wram_omega)).symm.trans hal
        exact ⟨hal', hfm5_out _ (by wram_omega), hfm5_out _ (by wram_omega),
          (hp1_pool.ends_lt h hal').1, (hp1_pool.ends_lt h hal').2⟩
      refine ⟨fun h hal hin hgt => ?_, fun u hu => ?_, fun v hv => ?_, fun h hal hin hnot => ?_⟩
      · have := h.isLt
        obtain ⟨hal', hu', hv', hu0, hv0⟩ := hkeep_edge h hal
        have hin' : x1.mem (aInH P base + h.val) = 1 := by rwa [hfm5_out _ (by wram_omega)] at hin
        rw [hu', hv', hfm5_out (aDegHL P base + _) (by wram_omega),
          hfm5_out (aDegHR P base + _) (by wram_omega)] at hgt
        rw [hu', hv', hfm5_out (aInOvL P base + _) (by wram_omega),
          hfm5_out (aInOvR P base + _) (by wram_omega)]
        exact hp1 h hal' hin' hgt
      · have := u.isLt
        rw [hfm5_out (aDegHL P base + u.val) (by wram_omega)] at hu
        rw [hfm5_out (aInScL P base + u.val) (by wram_omega)]
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at fm5 hv_lt
          rw [fm5 (aScanDegL P base + u.val) (by wram_omega)] at hu
          exact hl1L u (by simp) hu
        · simp only [↓reduceIte] at fm5 msc5 hv_lt
          by_cases h' : u.val = xV
          · rw [h', msc5] at hu
            omega
          · rw [fm5 (aScanDegL P base + u.val) (by omega)] at hu
            exact hl1L u (fun _ => h') hu
      · have := v.isLt
        rw [hfm5_out (aDegHR P base + v.val) (by wram_omega)] at hv
        rw [hfm5_out (aInScR P base + v.val) (by wram_omega)]
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at fm5 msc5 hv_lt
          by_cases h' : v.val = xV
          · rw [h', msc5] at hv
            omega
          · rw [fm5 (aScanDegR P base + v.val) (by omega)] at hv
            exact hl1R v (fun _ => h') hv
        · simp only [↓reduceIte] at fm5 hv_lt
          rw [fm5 (aScanDegR P base + v.val) (by wram_omega)] at hv
          exact hl1R v (by simp) hv
      · have := h.isLt
        have hne_end : x5.mem ((if isLeft then aUEnd P base else aVEnd P base) + h.val) ≠ xV :=
          fun heq => hnot ((hmem_xs h.val).mpr ⟨h, rfl, hal, heq⟩)
        obtain ⟨hal', hu', hv', hu0, hv0⟩ := hkeep_edge h hal
        have hin' : x1.mem (aInH P base + h.val) = 0 := by rwa [hfm5_out _ (by wram_omega)] at hin
        rw [hu', hv']
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at hne_end fm5 hv_lt
          rw [hv'] at hne_end
          rw [fm5 (aScanDegL P base + _) (by wram_omega), fm5 (aScanDegR P base + _) (by omega)]
          exact hl2 h hal' hin'
        · simp only [↓reduceIte] at hne_end fm5 hv_lt
          rw [hu'] at hne_end
          rw [fm5 (aScanDegL P base + _) (by omega), fm5 (aScanDegR P base + _) (by wram_omega)]
          exact hl2 h hal' hin'
    have hpot5 : memPotMaint P base x5.mem + P.cSc * (P.gamma + 1) ≤ memPotMaint P base x1.mem := by
      unfold memPotMaint
      rw [hfm5_out (base + sNumG) (by wram_omega), hfm5_out (base + sNumH) (by wram_omega),
        hfm5_out (base + sOvLLen) (by wram_omega), hfm5_out (base + sOvRLen) (by wram_omega),
        hfm5_out (base + sScLLen) (by wram_omega), hfm5_out (base + sScRLen) (by wram_omega)]
      have hs1 : (∑ u : Fin P.nL, (x5.mem (aDegHL P base + u.val)) ^ 2) =
          ∑ u : Fin P.nL, (x1.mem (aDegHL P base + u.val)) ^ 2 :=
        Finset.sum_congr rfl fun u _ => by
          have := u.isLt
          rw [hfm5_out _ (by wram_omega)]
      have hs2 : (∑ v : Fin P.nR, (x5.mem (aDegHR P base + v.val)) ^ 2) =
          ∑ v : Fin P.nR, (x1.mem (aDegHR P base + v.val)) ^ 2 :=
        Finset.sum_congr rfl fun v _ => by
          have := v.isLt
          rw [hfm5_out _ (by wram_omega)]
      rw [hs1, hs2]
      have hsum_reset : ∀ {cap degB scanB : ℕ} (hxV : xV < cap),
          (∀ u < cap, x5.mem (degB + u) = x1.mem (degB + u)) →
          x5.mem (scanB + xV) = x1.mem (degB + xV) →
          (∀ u < cap, u ≠ xV → x5.mem (scanB + u) = x1.mem (scanB + u)) →
          (∑ u : Fin cap, (x5.mem (scanB + u.val) - x5.mem (degB + u.val))) +
              (x1.mem (scanB + xV) - x1.mem (degB + xV)) =
            ∑ u : Fin cap, (x1.mem (scanB + u.val) - x1.mem (degB + u.val)) := by
        intro cap degB scanB hxV hdeg hmsc hsc_ne
        have heq : (∑ u : Fin cap, (x5.mem (scanB + u.val) - x5.mem (degB + u.val))) =
            ∑ u : Fin cap,
              (if u = ⟨xV, hxV⟩ then 0 else x1.mem (scanB + u.val) - x1.mem (degB + u.val)) :=
          Finset.sum_congr rfl fun u _ => by
            by_cases h' : u = ⟨xV, hxV⟩
            · subst h'
              simp only [↓reduceIte, hmsc, hdeg xV hxV, Nat.sub_self]
            · simp only [h', ↓reduceIte, hsc_ne u.val u.isLt (fun hc => h' (Fin.ext hc)),
                hdeg u.val u.isLt]
        have hsat := sum_update_at (fun u : Fin cap =>
          x1.mem (scanB + u.val) - x1.mem (degB + u.val)) ⟨xV, hxV⟩ 0
        dsimp only at hsat
        omega
      have hsum_same {cap degB scanB : ℕ}
          (hdeg : ∀ u < cap, x5.mem (degB + u) = x1.mem (degB + u))
          (hsc : ∀ u < cap, x5.mem (scanB + u) = x1.mem (scanB + u)) :
          (∑ u : Fin cap, (x5.mem (scanB + u.val) - x5.mem (degB + u.val))) =
            ∑ u : Fin cap, (x1.mem (scanB + u.val) - x1.mem (degB + u.val)) :=
        Finset.sum_congr rfl fun u _ => by rw [hsc u.val u.isLt, hdeg u.val u.isLt]
      have hsc_drop : ((∑ u : Fin P.nL,
            (x5.mem (aScanDegL P base + u.val) - x5.mem (aDegHL P base + u.val))) +
          (∑ v : Fin P.nR,
            (x5.mem (aScanDegR P base + v.val) - x5.mem (aDegHR P base + v.val)))) +
            (P.gamma + 1) ≤
          (∑ u : Fin P.nL, (x1.mem (aScanDegL P base + u.val) - x1.mem (aDegHL P base + u.val))) +
          (∑ v : Fin P.nR,
            (x1.mem (aScanDegR P base + v.val) - x1.mem (aDegHR P base + v.val))) := by
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at fm5 msc5 hv_lt hgt
          have hL := hsum_same (cap := P.nL) (degB := aDegHL P base) (scanB := aScanDegL P base)
            (fun _ _ => fm5 _ (by wram_omega)) (fun _ _ => fm5 _ (by wram_omega))
          have hR := hsum_reset hv_lt (fun _ _ => fm5 _ (by wram_omega)) msc5
            (fun _ _ hne => fm5 _ (by omega))
          omega
        · simp only [↓reduceIte] at fm5 msc5 hv_lt hgt
          have hR := hsum_same (cap := P.nR) (degB := aDegHR P base) (scanB := aScanDegR P base)
            (fun _ _ => fm5 _ (by wram_omega)) (fun _ _ => fm5 _ (by wram_omega))
          have hL := hsum_reset hv_lt (fun _ _ => fm5 _ (by wram_omega)) msc5
            (fun _ _ hne => fm5 _ (by omega))
          omega
      nlinarith only [hsc_drop]
    obtain ⟨y, T, e7, by_, h0y, h1y, hbty, hbsy, hgy, hmf7, hsy, hmy, hpot7⟩ :=
      exec_scanGEdgesLoop (isLeft := isLeft) hw xs hch.nodup
        (fun k hk => by
          obtain ⟨h, rfl, hal, _⟩ := (hmem_xs k).mp hk
          exact ⟨h.isLt, hm6 ▸ hal⟩)
        (by
          rw [rv6, hch.head_eq]
          cases xs <;> rfl)
        (fun i hi => by
          rw [hm6, hch.next_eq i hi]
          by_cases hlt : i + 1 < xs.length <;> simp [hlt, optSucc])
        b6 ((rr6 rZero (by decide) (by decide)).trans ((rr5 rZero (by decide)).trans
          ((hrr4 rZero (by decide) (by decide) (by decide)).trans ((rr1 rZero
            (by decide) (by decide) (by decide)).trans h0))))
        ((rr6 rOne (by decide) (by decide)).trans ((rr5 rOne (by decide)).trans
          ((hrr4 rOne (by decide) (by decide) (by decide)).trans ((rr1 rOne
            (by decide) (by decide) (by decide)).trans h1))))
        ((rr6 rBeta (by decide) (by decide)).trans ((rr5 rBeta (by decide)).trans
          ((hrr4 rBeta (by decide) (by decide) (by decide)).trans ((rr1 rBeta
            (by decide) (by decide) (by decide)).trans hbt))))
        ((rr6 rBetaScan (by decide) (by decide)).trans ((rr5 rBetaScan (by decide)).trans
          ((hrr4 rBetaScan (by decide) (by decide) (by decide)).trans ((rr1 rBetaScan
            (by decide) (by decide) (by decide)).trans hbs))))
        ((rr6 rGamma (by decide) (by decide)).trans ((rr5 rGamma (by decide)).trans hg4))
        (hm6 ▸ hhdr5) (hm6 ▸ hmf5.pool hp1_pool) (hm6 ▸ hsub5) (hm6 ▸ hinv5)
    rw [hm6] at hmf7 hpot7
    have hcSc := cSc_mul_gamma_succ_ge P
    have hcScF : P.cScFull = 60 * P.maxSide + 100 := rfl
    refine ⟨y, 18 + (5 + (5 + (1 + ((5 + (5 + T)) + 1)))), ?_, by_, h0y, h1y, hbty, hbsy, hgy,
      hmf1.trans (hmf5.trans hmf7), hsy, hmy, by omega⟩
    cases isLeft <;> exact e1.seq (e2.seq (e3.seq (e4.seq ((e5.seq (e6.seq e7)).branch_pos hc_gt))))
  · have hnc_gt : ¬(Cond.lt rGamma rVal).Holds x4 := by
      rw [Cond.holds_lt, hg4]
      simpa [x4] using hgt
    have hm_x1 : EDCSMaintInv P base x1.mem :=
      { p1_queued := hp1
        l1_queuedL := fun u hu => by
          cases isLeft
          · exact hl1L u (by simp) hu
          · simp only [↓reduceIte] at hgt
            by_cases h' : u.val = xV
            · rw [h'] at hu
              omega
            · exact hl1L u (fun _ => h') hu
        l1_queuedR := fun v hv => by
          cases isLeft
          · simp only [Bool.false_eq_true, ↓reduceIte] at hgt
            by_cases h' : v.val = xV
            · rw [h'] at hv
              omega
            · exact hl1R v (fun _ => h') hv
          · exact hl1R v (by simp) hv
        l2_scan := hl2 }
    refine ⟨x4, 18 + (5 + (5 + (1 + (1 + 2)))), ?_, by wram_simp [x4, b3],
      (hrr4 rZero (by decide) (by decide) (by decide)).trans ((rr1 rZero
        (by decide) (by decide) (by decide)).trans h0),
      (hrr4 rOne (by decide) (by decide) (by decide)).trans ((rr1 rOne
        (by decide) (by decide) (by decide)).trans h1),
      (hrr4 rBeta (by decide) (by decide) (by decide)).trans ((rr1 rBeta
        (by decide) (by decide) (by decide)).trans hbt),
      (hrr4 rBetaScan (by decide) (by decide) (by decide)).trans ((rr1 rBetaScan
        (by decide) (by decide) (by decide)).trans hbs),
      hg4, hm3.symm ▸ hmf1, hm3 ▸ hsub1, hm3 ▸ hm_x1, by
        dsimp only [x4, Data.set_mem]
        rw [hm3]
        omega⟩
    cases isLeft <;>
      exact e1.seq (e2.seq (e3.seq (e4.seq ((exec_nop_step (w := w) rVal x4).branch_neg hnc_gt))))

/-- Compute `rWork := ovLLen + ovRLen + scLLen + scRLen` (`15` insts). -/
private def calcWorkCode : Code .standard 48 :=
  .seq (loadHdr rWork sOvLLen)
    (.seq (loadHdr rVal sOvRLen)
      (.seq (ram[ rWork ← rWork + rVal ])
        (.seq (loadHdr rVal sScLLen)
          (.seq (ram[ rWork ← rWork + rVal ])
            (.seq (loadHdr rVal sScRLen)
              (ram[ rWork ← rWork + rVal ]))))))

private def maintainBody : Code .standard 48 :=
  .seq (loadHdr rVal sOvLLen)
    (.seq (.branch (.lt rZero rVal) (overfullScanSideCode true)
      (.seq (loadHdr rVal sOvRLen)
        (.branch (.lt rZero rVal) (overfullScanSideCode false)
          (.seq (loadHdr rVal sScLLen)
            (.branch (.lt rZero rVal) (scanGEdgesSideCode true)
              (scanGEdgesSideCode false))))))
      calcWorkCode)

/-- Full lazy-scan EDCS maintenance loop draining all four work stacks. -/
def maintainCode : Code .standard 48 :=
  .seq (loadHdr rBeta sBeta)
    (.seq (loadHdr rBetaScan sBetaScan)
      (.seq (loadHdr rGamma sGamma)
        (.seq calcWorkCode
          (.loop (.lt rZero rWork) maintainBody))))

private theorem exec_calcWorkCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (hs : SubgraphInv P base x.mem) :
    ∃ y, ExecWithin w calcWorkCode x y 15 ∧ y.mem = x.mem ∧ y.regs rBase = base ∧
      y.regs rWork = x.mem (base + sOvLLen) + x.mem (base + sOvRLen) +
        x.mem (base + sScLLen) + x.mem (base + sScRLen) ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rWork → y.regs i = x.regs i) := by
  have h1 := hs.ovLLen_le
  have h2 := hs.ovRLen_le
  have h3 := hs.scLLen_le
  have h4 := hs.scRLen_le
  have hfk := fits_aHK hw
  have hfit_sum : Fits w (x.mem (base + sOvLLen) + x.mem (base + sOvRLen) +
      x.mem (base + sScLLen) + x.mem (base + sScRLen)) := by wram_omega
  have hadd (slot acc : ℕ) (s : Data 48) (hsb : s.regs rBase = base) (hsw : s.regs rWork = acc)
      (hsm : s.mem = x.mem) (hslot : slot < 64)
      (hfit_acc : Fits w (acc + x.mem (base + slot))) :
      ∃ s1 s2, ExecWithin w (loadHdr rVal slot) s s1 3 ∧
        ExecWithin w (ram[ rWork ← rWork + rVal ] : Code .standard 48) s1 s2 1 ∧
        s2.mem = x.mem ∧ s2.regs rBase = base ∧ s2.regs rWork = acc + x.mem (base + slot) ∧
        (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rWork → s2.regs i = s.regs i) := by
    obtain ⟨s1, e1, m1, b1, rv1, rr1⟩ :=
      exec_loadHdr_step (dst := rVal) (slot := slot) (by decide) hsb (fits_hdr hw hslot)
    rw [hsm] at rv1
    have e2 : ExecWithin w (ram[ rWork ← rWork + rVal ] : Code .standard 48) s1
        (s1.set rWork (acc + x.mem (base + slot))) 1 := by
      refine WP.execWithin ?_
      have hrw : s1.regs rWork = acc := (rr1 rWork (by decide) (by decide)).trans hsw
      wram_exec [hrw, rv1, hfit_acc]
      rfl
    refine ⟨s1, _, e1, e2, m1.trans hsm, by wram_simp [b1], by wram_simp, fun i h1' h2' h3' => ?_⟩
    simp only [Data.set]
    update_simp
    exact rr1 i h1' h2'
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ :=
    exec_loadHdr_step (dst := rWork) (slot := sOvLLen) (by decide) hb (fits_hdr hw (by decide))
  obtain ⟨x2, x3, e2, e3, m3, b3, rw3, rr3⟩ :=
    hadd sOvRLen _ x1 b1 rv1 m1 (by decide) (by fits)
  obtain ⟨x4, x5, e4, e5, m5, b5, rw5, rr5⟩ :=
    hadd sScLLen _ x3 b3 rw3 m3 (by decide) (by fits)
  obtain ⟨x6, x7, e6, e7, m7, b7, rw7, rr7⟩ := hadd sScRLen _ x5 b5 rw5 m5 (by decide) hfit_sum
  exact ⟨x7, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7))))), m7, b7, rw7,
    fun i h1' h2' h3' =>
      (rr7 i h1' h2' h3').trans ((rr5 i h1' h2' h3').trans
        ((rr3 i h1' h2' h3').trans (rr1 i h1' h3')))⟩

private theorem exec_maintainLoop {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x₀ : Data 48}
    (hb₀ : x₀.regs rBase = base) (h0₀ : x₀.regs rZero = 0) (h1₀ : x₀.regs rOne = 1)
    (hbt₀ : x₀.regs rBeta = P.beta) (hbs₀ : x₀.regs rBetaScan = P.betaScan)
    (hg₀ : x₀.regs rGamma = P.gamma)
    (hwk₀ : x₀.regs rWork = x₀.mem (base + sOvLLen) + x₀.mem (base + sOvRLen) +
      x₀.mem (base + sScLLen) + x₀.mem (base + sScRLen))
    (hhdr₀ : HdrInv P base x₀.mem) (hp₀ : PoolInv P base x₀.mem) (hs₀ : SubgraphInv P base x₀.mem)
    (hm₀ : EDCSMaintInv P base x₀.mem) :
    ∃ y T, ExecWithin w (.loop (.lt rZero rWork) maintainBody) x₀ y T ∧
      y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      MaintFrame P base x₀.mem y.mem ∧ SubgraphInv P base y.mem ∧ EDCSMaintInv P base y.mem ∧
      y.mem (base + sOvLLen) = 0 ∧ y.mem (base + sOvRLen) = 0 ∧
      y.mem (base + sScLLen) = 0 ∧ y.mem (base + sScRLen) = 0 ∧
      T + memPotMaint P base y.mem ≤ memPotMaint P base x₀.mem + 2 := by
  let I : Data 48 → Prop := fun s =>
    s.regs rBase = base ∧ s.regs rZero = 0 ∧ s.regs rOne = 1 ∧
    s.regs rBeta = P.beta ∧ s.regs rBetaScan = P.betaScan ∧ s.regs rGamma = P.gamma ∧
    s.regs rWork = s.mem (base + sOvLLen) + s.mem (base + sOvRLen) +
      s.mem (base + sScLLen) + s.mem (base + sScRLen) ∧
    MaintFrame P base x₀.mem s.mem ∧ SubgraphInv P base s.mem ∧ EDCSMaintInv P base s.mem
  let Φ : Data 48 → ℕ := fun s => memPotMaint P base s.mem
  have hbody : ∀ x, I x → (Cond.lt rZero rWork).Holds x →
      ∃ y T, ExecWithin w maintainBody x y T ∧ I y ∧ T + 2 + Φ y ≤ Φ x := by
    intro x ⟨hb, h0, h1, hbt, hbs, hg, hwk, hmf₀, hs, hm⟩ hc_loop
    have hhdr : HdrInv P base x.mem := hmf₀.hdr hhdr₀
    have hp : PoolInv P base x.mem := hmf₀.pool hp₀
    rw [Cond.holds_lt, h0] at hc_loop
    have hload_slot : ∀ (slot : ℕ), slot < 64 → ∀ {s : Data 48},
        s.mem = x.mem → s.regs rBase = base →
        (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → s.regs i = x.regs i) →
        ∃ s', ExecWithin w (loadHdr rVal slot) s s' 3 ∧ s'.mem = x.mem ∧ s'.regs rBase = base ∧
          s'.regs rVal = x.mem (base + slot) ∧ s'.regs rZero = 0 ∧
          (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → s'.regs i = x.regs i) := by
      intro slot hsl s hms hbs' hrrs
      obtain ⟨s', es, ms, bs, rvs, rrs⟩ := exec_loadHdr_step (w := w) (base := base)
        (slot := slot) (dst := rVal) (x := s) (by decide) hbs' (fits_hdr hw hsl)
      have hrrs' : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → s'.regs i = x.regs i :=
        fun i h1' h2' => (rrs i h1' h2').trans (hrrs i h1' h2')
      exact ⟨s', es, ms.trans hms, bs, hms ▸ rvs, (hrrs' rZero (by decide) (by decide)).trans h0,
        hrrs'⟩
    obtain ⟨x1, e1, m1, b1, rv1, h0_1, rr1⟩ :=
      hload_slot sOvLLen (by decide) rfl hb (fun _ _ _ => rfl)
    let Post : Data 48 → Prop := fun z =>
      z.regs rBase = base ∧ z.regs rZero = 0 ∧ z.regs rOne = 1 ∧
      z.regs rBeta = P.beta ∧ z.regs rBetaScan = P.betaScan ∧ z.regs rGamma = P.gamma ∧
      MaintFrame P base x.mem z.mem ∧ SubgraphInv P base z.mem ∧ EDCSMaintInv P base z.mem
    have hdisp_call : ∀ (isOv isLeft : Bool) {s : Data 48},
        s.mem = x.mem → s.regs rBase = base →
        (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → s.regs i = x.regs i) →
        0 < x.mem (base + stackLenSlot isOv isLeft) →
        ∃ z Tz, ExecWithin w
            (if isOv then overfullScanSideCode isLeft else scanGEdgesSideCode isLeft) s z Tz ∧
          Post z ∧ Tz + 35 + memPotMaint P base z.mem ≤ memPotMaint P base x.mem := by
      intro isOv isLeft s hms hbs' hrrs hpos
      have h0s : s.regs rZero = 0 := (hrrs rZero (by decide) (by decide)).trans h0
      have h1s : s.regs rOne = 1 := (hrrs rOne (by decide) (by decide)).trans h1
      have hbts : s.regs rBeta = P.beta := (hrrs rBeta (by decide) (by decide)).trans hbt
      have hbss : s.regs rBetaScan = P.betaScan :=
        (hrrs rBetaScan (by decide) (by decide)).trans hbs
      have hgs : s.regs rGamma = P.gamma := (hrrs rGamma (by decide) (by decide)).trans hg
      cases isOv
      · obtain ⟨z, Tz, ez, bz, h0z, h1z, hbtz, hbsz, hgz, hmfz, hsz, hmz, hpotz⟩ :=
          exec_scanGEdgesSideCode (isLeft := isLeft) hw hbs' h0s h1s hbts hbss hgs
            (hms ▸ hhdr) (hms ▸ hp) (hms ▸ hs) (hms ▸ hm)
            (hms ▸ by cases isLeft <;> simpa [stackLenSlot] using hpos)
        exact ⟨z, Tz, ez, ⟨bz, h0z, h1z, hbtz, hbsz, hgz, hms ▸ hmfz, hsz, hmz⟩, hms ▸ hpotz⟩
      · obtain ⟨z, Tz, ez, bz, h0z, h1z, hbtz, hbsz, hgz, hmfz, hsz, hmz, hpotz⟩ :=
          exec_overfullScanSideCode (isLeft := isLeft) hw hbs' h0s h1s hbts hbss hgs
            (hms ▸ hhdr) (hms ▸ hp) (hms ▸ hs) (hms ▸ hm)
            (hms ▸ by cases isLeft <;> simpa [stackLenSlot] using hpos)
        exact ⟨z, Tz, ez, ⟨bz, h0z, h1z, hbtz, hbsz, hgz, hms ▸ hmfz, hsz, hmz⟩, hms ▸ hpotz⟩
    have htry_disp (isOv isLeft : Bool) (b : ℕ) (hb_le : b + 2 ≤ 35)
        {s : Data 48} {cElse : Code .standard 48}
        (hms : s.mem = x.mem) (hbs' : s.regs rBase = base)
        (hrv : s.regs rVal = x.mem (base + stackLenSlot isOv isLeft)) (h0s : s.regs rZero = 0)
        (hrrs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → s.regs i = x.regs i)
        (helse : ¬0 < x.mem (base + stackLenSlot isOv isLeft) →
          ∃ z Tz, ExecWithin w cElse s z Tz ∧ Post z ∧
            Tz + (b + 2) + memPotMaint P base z.mem ≤ memPotMaint P base x.mem) :
        ∃ z Tz, ExecWithin w (.branch (.lt rZero rVal)
            (if isOv then overfullScanSideCode isLeft else scanGEdgesSideCode isLeft) cElse)
            s z Tz ∧
          Post z ∧ Tz + b + memPotMaint P base z.mem ≤ memPotMaint P base x.mem := by
      by_cases hp' : 0 < x.mem (base + stackLenSlot isOv isLeft)
      · obtain ⟨z, Tz, ez, hpz, hpotz⟩ := hdisp_call isOv isLeft hms hbs' hrrs hp'
        exact ⟨z, Tz + 1, ez.branch_pos ((Cond.holds_lt ..).mpr (h0s.symm ▸ hrv.symm ▸ hp')),
          hpz, by omega⟩
      · obtain ⟨z, Tz, ez, hpz, hpotz⟩ := helse hp'
        exact ⟨z, Tz + 2, ez.branch_neg (mt (Cond.holds_lt ..).mp (h0s.symm ▸ hrv.symm ▸ hp')),
          hpz, by omega⟩
    have hdisp := htry_disp true true 20 (by omega) m1 b1 rv1 h0_1 rr1 fun h1p => by
      obtain ⟨x2, e2, hm2, b2, rv2, h0_2, hrr2⟩ := hload_slot sOvRLen (by decide) m1 b1 rr1
      obtain ⟨z, Tz, ez, hpz, hpotz⟩ :=
        htry_disp true false 25 (by omega) hm2 b2 rv2 h0_2 hrr2 fun h2p => by
          obtain ⟨x3, e3, hm3, b3, rv3, h0_3, hrr3⟩ := hload_slot sScLLen (by decide) hm2 b2 hrr2
          obtain ⟨z, Tz, ez, hpz, hpotz⟩ :=
            htry_disp false true 30 (by omega) hm3 b3 rv3 h0_3 hrr3 fun h3p => by
              obtain ⟨z, Tz, ez, hpz, hpotz⟩ := hdisp_call false false hm3 b3 hrr3 (by
                dsimp only [stackLenSlot] at h1p h2p h3p ⊢
                rw [hwk] at hc_loop
                omega)
              exact ⟨z, Tz, ez, hpz, by omega⟩
          exact ⟨z, 3 + Tz, e3.seq ez, hpz, by omega⟩
      exact ⟨z, 3 + Tz, e2.seq ez, hpz, by omega⟩
    obtain ⟨x2, T2, e2, ⟨b2, h02, h12, hbt2, hbs2, hg2, hmf2, hs2, hm2⟩, hpot2⟩ := hdisp
    obtain ⟨x3, e3, m3, b3, hwk3, rr3⟩ := exec_calcWorkCode hw b2 hs2
    exact ⟨x3, 3 + (T2 + 15), e1.seq (e2.seq e3),
      ⟨b3, (rr3 rZero (by decide) (by decide) (by decide)).trans h02,
       (rr3 rOne (by decide) (by decide) (by decide)).trans h12,
       (rr3 rBeta (by decide) (by decide) (by decide)).trans hbt2,
       (rr3 rBetaScan (by decide) (by decide) (by decide)).trans hbs2,
       (rr3 rGamma (by decide) (by decide) (by decide)).trans hg2,
       m3.symm ▸ hwk3, m3.symm ▸ hmf₀.trans hmf2, m3 ▸ hs2, m3 ▸ hm2⟩,
      by
        dsimp only [Φ]
        rw [m3]
        omega⟩
  obtain ⟨y, T, he_loop, ⟨hyb, hy0, hy1, _, _, _, hywk, hymf, hys, hym⟩, hnc, hΦ⟩ :=
    ExecWithin.loop_potential_retain I Φ hbody
      ⟨hb₀, h0₀, h1₀, hbt₀, hbs₀, hg₀, hwk₀, MaintFrame.refl, hs₀, hm₀⟩
  rw [Cond.holds_lt, hy0] at hnc
  exact ⟨y, T, he_loop, hyb, hy0, hy1, hymf, hys, hym,
    by omega, by omega, by omega, by omega, by
      dsimp only [Φ] at hΦ
      omega⟩

/-- Execution certificate for `maintainCode`: terminates and drains all four lazy-scan maintenance
work stacks (`ovStackL/R`, `scStackL/R`) while preserving `MaintFrame`, `SubgraphInv`, and
`EDCSMaintInv`, with total step count `T` satisfying
`T + memPotMaint P base y.mem ≤ memPotMaint P base x.mem + 26`. -/
theorem exec_maintainCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hm : EDCSMaintInv P base x.mem) :
    ∃ y T, ExecWithin w maintainCode x y T ∧
      y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      MaintFrame P base x.mem y.mem ∧ SubgraphInv P base y.mem ∧ EDCSMaintInv P base y.mem ∧
      y.mem (base + sOvLLen) = 0 ∧ y.mem (base + sOvRLen) = 0 ∧
      y.mem (base + sScLLen) = 0 ∧ y.mem (base + sScRLen) = 0 ∧
      T + memPotMaint P base y.mem ≤ memPotMaint P base x.mem + 26 := by
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sBeta) (dst := rBeta) (by decide) hb (fits_hdr hw (by decide))
  rw [hhdr.hBeta] at rv1
  obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sBetaScan) (dst := rBetaScan) (by decide) b1 (fits_hdr hw (by decide))
  rw [m1, hhdr.hBetaScan] at rv2
  obtain ⟨x3, e3, m3, b3, rv3, rr3⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sGamma) (dst := rGamma) (by decide) b2 (fits_hdr hw (by decide))
  rw [m2, m1, hhdr.hGamma] at rv3
  have hm3 : x3.mem = x.mem := m3.trans (m2.trans m1)
  obtain ⟨x4, e4, m4, b4, hwk4, rr4⟩ := exec_calcWorkCode hw b3 (hm3 ▸ hs)
  have hm4 : x4.mem = x.mem := m4.trans hm3
  obtain ⟨y, T, e5, by_, h0y, h1y, hmfy, hsy, hmy, he1, he2, he3, he4, hpoty⟩ :=
    exec_maintainLoop hw b4
      ((rr4 rZero (by decide) (by decide) (by decide)).trans ((rr3 rZero
        (by decide) (by decide)).trans ((rr2 rZero (by decide) (by decide)).trans ((rr1 rZero
          (by decide) (by decide)).trans h0))))
      ((rr4 rOne (by decide) (by decide) (by decide)).trans ((rr3 rOne
        (by decide) (by decide)).trans ((rr2 rOne (by decide) (by decide)).trans ((rr1 rOne
          (by decide) (by decide)).trans h1))))
      ((rr4 rBeta (by decide) (by decide) (by decide)).trans ((rr3 rBeta
        (by decide) (by decide)).trans ((rr2 rBeta (by decide) (by decide)).trans rv1)))
      ((rr4 rBetaScan (by decide) (by decide) (by decide)).trans ((rr3 rBetaScan
        (by decide) (by decide)).trans rv2))
      ((rr4 rGamma (by decide) (by decide) (by decide)).trans rv3) (m4.symm ▸ hwk4)
      (hm4 ▸ hhdr) (hm4 ▸ hp) (hm4 ▸ hs) (hm4 ▸ hm)
  rw [hm4] at hmfy hpoty
  exact ⟨y, 3 + (3 + (3 + (15 + T))), e1.seq (e2.seq (e3.seq (e4.seq e5))),
    by_, h0y, h1y, hmfy, hsy, hmy, he1, he2, he3, he4, by omega⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
