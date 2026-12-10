/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core
-- Maintenance subroutines share the private Word-RAM layout helpers and step lemmas of `EDCS.Core`.
import all CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Tactic.Fits
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

local macro "edcs_addr" : tactic =>
  `(tactic| (
    dsimp only [sNL, sNR, sMaxE, sBeta, sBetaScan, sGamma, sPhasesK, sEpochR,
      sBump, sFreeTop, sNumG, sNumH, sActLCnt, sActRCnt, sOvLLen, sOvRLen,
      sScLLen, sScRLen, sMatchCard, sEpochRem, sEpochTau,
      pUEnd, pVEnd, pAlive, pInH, pPrevL, pNextL, pPrevR, pNextR,
      pPosHL, pPosHR, pInM, pPosM, pMatchEdges, pFreeStack,
      pHeadL, pDegHL, pScanDegL, pActL, pActLPos, pMatchL, pOvStackL, pInOvL, pScStackL, pInScL,
      pHeadR, pDegHR, pScanDegR, pActR, pActRPos, pMatchR, pOvStackR, pInOvR, pScStackR, pInScR,
      pAdjHL, pAdjHR, pHK,
      aUEnd, aVEnd, aAlive, aInH, aPrevL, aNextL, aPrevR, aNextR,
      aPosHL, aPosHR, aInM, aPosM, aMatchEdges, aFreeStack,
      aHeadL, aDegHL, aScanDegL, aActL, aActLPos, aMatchL, aOvStackL, aInOvL, aScStackL, aInScL,
      aHeadR, aDegHR, aScanDegR, aActR, aActRPos, aMatchR, aOvStackR, aInOvR, aScStackR, aInScR,
      aAdjHL, aAdjHR, aHK, aRightBase, aLeftBase, Params.space, Params.wordBound]
    omega))


/-! ### Section 4.8: Lazy-Scan EDCS Maintenance (`addToH`, `removeFromH`, `overfullScan`,
`scanGEdges`, `maintainCode`) -/

private theorem kFlip_mul_deltaGap_ge_add (P : Params) :
    320 + 2 * P.cOv ≤ P.kFlip * P.deltaGap := by
  have hd : 0 < P.deltaGap := P.deltaGap_pos
  unfold Params.kFlip
  have hlt := Nat.lt_div_mul_add
    (a := max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + P.deltaGap - 1) (b := P.deltaGap) hd
  have hmax : 320 + 2 * P.cOv ≤ max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) := le_max_left _ _
  have hr : ((max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + P.deltaGap - 1) / P.deltaGap + 1) *
      P.deltaGap =
      (max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + P.deltaGap - 1) / P.deltaGap * P.deltaGap +
        P.deltaGap := by ring
  omega

private theorem kFlip_mul_deltaGap_ge_rem (P : Params) :
    320 + 2 * P.cSc + 160 ≤ P.kFlip * P.deltaGap := by
  have hd : 0 < P.deltaGap := P.deltaGap_pos
  unfold Params.kFlip
  have hlt := Nat.lt_div_mul_add
    (a := max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + P.deltaGap - 1) (b := P.deltaGap) hd
  have hmax : 320 + 2 * P.cSc + 160 ≤ max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) :=
    le_max_right _ _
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

private theorem mul_add_inj {u v p q b : ℕ} (hp : p < b) (hq : q < b)
    (heq : u * b + p = v * b + q) : u = v ∧ p = q := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le p) hp
  have heq' : b * u + p = b * v + q := by simpa only [Nat.mul_comm] using heq
  have hdiv : (b * u + p) / b = (b * v + q) / b := congrArg (· / b) heq'
  have hmod : (b * u + p) % b = (b * v + q) % b := congrArg (· % b) heq'
  rw [Nat.mul_add_div hb, Nat.mul_add_div hb, Nat.div_eq_of_lt hp, Nat.div_eq_of_lt hq] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at hmod
  exact ⟨by omega, hmod⟩

private theorem exec_noop_reg {w : ℕ} (r : Fin 48) (x : Data 48) :
    ExecWithin w (ram[ r ← r ] : Code .standard 48) x x 1 := by
  refine WP.execWithin ?_; wram_exec
  ext i; · by_cases hi : i = r <;> simp [Data.set]
  · rfl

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
  have hslot_lt : v * betaScan + x.mem (dB + v) < cap * betaScan := by
    have h1 : (v + 1) * betaScan ≤ cap * betaScan := Nat.mul_le_mul_right _ hv_lt
    have h2 : (v + 1) * betaScan = v * betaScan + betaScan := by ring
    omega
  set d := x.mem (dB + v) with hd_def
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 hb hv_reg (hfit_s degPtr
      (by simp)) (by rw [hpd]; exact hf_d.of_le (by omega))
  rw [hpd] at rv1
  have hh1 : x1.regs rH = h := (rr1 rH (by decide) (by decide)).trans hh_reg
  obtain ⟨x2, e2, b2, rr2, mp2, fm2⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := h) (val := d) (idx := rH) (src := rVal)
    (by decide) (by decide) b1 hh1 rv1 (hfit_s posPtr (by simp))
    (by rw [m1, hpp]; exact hf_p.of_le (by omega))
  rw [m1, hpp] at mp2 fm2
  have hv2 : x2.regs vReg = v :=
    (rr2 vReg hv_ne.1).trans ((rr1 vReg hv_ne.1 hv_ne.2.1).trans hv_reg)
  have hbs2 : x2.regs rBetaScan = betaScan :=
    (rr2 rBetaScan (by decide)).trans ((rr1 rBetaScan (by decide) (by decide)).trans hbs_reg)
  have hrv2 : x2.regs rVal = d := (rr2 rVal (by decide)).trans rv1
  have hh2 : x2.regs rH = h := (rr2 rH (by decide)).trans hh1
  have h1_2 : x2.regs rOne = 1 :=
    (rr2 rOne (by decide)).trans ((rr1 rOne (by decide) (by decide)).trans h1)
  have e3 : ExecWithin w
      (ram[ rVal2 ← vReg * rBetaScan; rVal2 ← rVal2 + rVal; rVal3 ← rH + rOne ] : Code .standard 48)
      x2 (((x2.set rVal2 (v * betaScan)).set rVal2 (v * betaScan + d)).set rVal3 (h + 1)) 3 := by
    refine WP.execWithin ?_
    have hf1 : Fits w (v * betaScan) := hf_adj.of_le (by omega)
    have hf2 : Fits w (v * betaScan + d) := hf_adj.of_le (by omega)
    have hf3 : Fits w (h + 1) := hf_m1.of_le (by omega)
    wram_exec [hv2, hbs2, hrv2, hh2, h1_2, hf1, hf2, hf3, hv_ne.2.2.1, hv_ne.2.2.2.1]
    rfl
  let x3 := ((x2.set rVal2 (v * betaScan)).set rVal2 (v * betaScan + d)).set rVal3 (h + 1)
  have hpadj3 : x3.mem (base + adjPtr) = adjB :=
    (fm2 _ ((hdisj_hdr adjPtr (by simp)).2.1 h hh_lt)).trans hpadj
  obtain ⟨x4, e4, b4, rr4, madj4, fm4⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := adjPtr) (idxVal := v * betaScan + d) (val := h + 1) (idx := rVal2) (src := rVal3)
    (x := x3) (by decide) (by decide) (by wram_simp [x3, b2]) (by wram_simp [x3])
    (by wram_simp [x3]) (hfit_s adjPtr (by simp))
    (by rw [hpadj3]; exact hf_adj.of_le (by omega))
  rw [hpadj3] at madj4 fm4
  have hrv4 : x4.regs rVal = d := (rr4 rVal (by decide)).trans (by wram_simp [x3, hrv2])
  have h1_4 : x4.regs rOne = 1 := (rr4 rOne (by decide)).trans (by wram_simp [x3, h1_2])
  have e5 : ExecWithin w (ram[ rVal ← rVal + rOne ] : Code .standard 48) x4
      (x4.set rVal (d + 1)) 1 := by
    refine WP.execWithin ?_
    have hf_d1 : Fits w (d + 1) := hf_b1.of_le (by omega)
    wram_exec [hrv4, h1_4, hf_d1]; rfl
  have hv5 : (x4.set rVal (d + 1)).regs vReg = v := by
    simp only [Data.set, Function.update_of_ne hv_ne.2.1]
    rw [rr4 vReg hv_ne.1]; dsimp only [x3]
    simp only [Data.set, Function.update_of_ne hv_ne.2.2.2.1, Function.update_of_ne hv_ne.2.2.1]
    exact hv2
  have hpd5 : (x4.set rVal (d + 1)).mem (base + degPtr) = dB :=
    (fm4 _ ((hdisj_hdr degPtr (by simp)).2.2 _ hslot_lt)).trans
      ((fm2 _ ((hdisj_hdr degPtr (by simp)).2.1 h hh_lt)).trans hpd)
  obtain ⟨x6, e6, b6, rr6, md6, fm6⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (val := d + 1) (idx := vReg) (src := rVal)
    (x := x4.set rVal (d + 1)) hv_ne.1 (by decide) (by wram_simp [b4]) hv5 (by wram_simp)
    (hfit_s degPtr (by simp)) (by rw [hpd5]; exact hf_d.of_le (by omega))
  rw [hpd5] at md6 fm6
  have hfm6 : ∀ a, a ≠ pB + h → a ≠ adjB + (v * betaScan + d) → a ≠ dB + v → x6.mem a = x.mem a :=
    fun a h1' h2' h3' => (fm6 a h3').trans ((fm4 a h2').trans (fm2 a h1'))
  have hrr6 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → x6.regs i = x.regs i :=
    fun i h1' h2' h3' h4' => by
      rw [rr6 i h1']; simp only [Data.set, Function.update_of_ne h2']
      rw [rr4 i h1']; dsimp only [x3]
      simp only [Data.set, Function.update_of_ne h4', Function.update_of_ne h3']
      exact (rr2 i h1').trans (rr1 i h1' h2')
  have hrv6 : x6.regs rVal = d + 1 := (rr6 rVal (by decide)).trans (by wram_simp)
  have h1_6 : x6.regs rOne = 1 :=
    (hrr6 rOne (by decide) (by decide) (by decide) (by decide)).trans h1
  have hv6 : x6.regs vReg = v :=
    (hrr6 vReg hv_ne.1 hv_ne.2.1 hv_ne.2.2.1 hv_ne.2.2.2.1).trans hv_reg
  -- Branch 1: update `act` if `d + 1 = 1` (`d = 0`).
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
      have hcnt6 : x6.mem (base + actCntSlot) = x.mem (base + actCntSlot) :=
        hfm6 _ ((hdisj_hdr actCntSlot (by simp)).2.1 h hh_lt)
          ((hdisj_hdr actCntSlot (by simp)).2.2 _ hslot_lt)
          ((hdisj_hdr actCntSlot (by simp)).1 v hv_lt).1
      have hcnt_lt_cap : x.mem (base + actCntSlot) < cap :=
        hact_old.cnt_lt_of_pos_zero hv_lt ((hact_old.pos_valid v hv_lt).1 hd0)
      have hact_old6 : ActInv cap (x6.mem (base + actCntSlot)) (fun i => x6.mem (aB + i))
          (fun u => x6.mem (apB + u)) (fun u => if u = v then 0 else x6.mem (dB + u)) := by
        rw [hcnt6]
        have ha_eq : ∀ i < cap, x6.mem (aB + i) = x.mem (aB + i) := fun i hi =>
          hfm6 _ (hdisj_arr.1 i hi h hh_lt).2.1 (hdisj_arr.2.1 i hi _ hslot_lt).2.1
            (hdisj_arr.2.2.2 v hv_lt i hi).1.symm
        have hap_eq : ∀ u < cap, x6.mem (apB + u) = x.mem (apB + u) := fun u hu =>
          hfm6 _ (hdisj_arr.1 u hu h hh_lt).2.2.1 (hdisj_arr.2.1 u hu _ hslot_lt).2.2.1
            (hdisj_arr.2.2.2 v hv_lt u hu).2.1.symm
        have hd_eq : ∀ u < cap,
          (if u = v then 0 else x6.mem (dB + u)) = x.mem (dB + u) := fun u hu => by
          by_cases huv : u = v
          · subst huv; simp [← hd_def, hd0]
          · simp only [huv, ↓reduceIte]
            exact hfm6 _ (hdisj_arr.1 u hu h hh_lt).1 (hdisj_arr.2.1 u hu _ hslot_lt).1 (by omega)
        refine ⟨hact_old.cnt_le, fun i hi => by
          have hav := hact_old.act_valid i hi
          rw [ha_eq i (lt_of_lt_of_le hi hact_old.cnt_le), hap_eq _ hav.1, hd_eq _ hav.1]
          exact hav,
          fun u hu => by
            rw [hap_eq u hu, hd_eq u hu]
            exact ⟨(hact_old.pos_valid u hu).1, fun hpos => by
              obtain ⟨i, hi, hp, ha⟩ := (hact_old.pos_valid u hu).2 hpos
              exact ⟨i, hi, hp, (ha_eq i (lt_of_lt_of_le hi hact_old.cnt_le)).trans ha⟩⟩⟩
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
        hact_old6 (by rw [md6]; omega)
        ⟨hfit_s actPtr (by simp), hfit_s actPosPtr (by simp), hfit_s actCntSlot (by simp)⟩
        ⟨hf_a, hf_ap⟩
      rw [hcnt6] at fm7
      exact ⟨x7, (e7.branch_pos hc).mono (by omega), b7, rr7, hact7,
        fun a h1' h2' h3' => fm7 a h1' (h2' _ hcnt_lt_cap) h3'⟩
    · have hnc : ¬(Cond.eq rVal rOne).Holds x6 := by rw [Cond.holds_eq, hrv6, h1_6]; omega
      have e7 := exec_noop_reg (w := w) rVal x6
      have hcnt6 : x6.mem (base + actCntSlot) = x.mem (base + actCntSlot) :=
        hfm6 _ ((hdisj_hdr actCntSlot (by simp)).2.1 h hh_lt)
          ((hdisj_hdr actCntSlot (by simp)).2.2 _ hslot_lt)
          ((hdisj_hdr actCntSlot (by simp)).1 v hv_lt).1
      have ha_eq : ∀ i < cap, x6.mem (aB + i) = x.mem (aB + i) := fun i hi =>
        hfm6 _ (hdisj_arr.1 i hi h hh_lt).2.1 (hdisj_arr.2.1 i hi _ hslot_lt).2.1
          (hdisj_arr.2.2.2 v hv_lt i hi).1.symm
      have hap_eq : ∀ u < cap, x6.mem (apB + u) = x.mem (apB + u) := fun u hu =>
        hfm6 _ (hdisj_arr.1 u hu h hh_lt).2.2.1 (hdisj_arr.2.1 u hu _ hslot_lt).2.2.1
          (hdisj_arr.2.2.2 v hv_lt u hu).2.1.symm
      have hact7 : ActInv cap (x6.mem (base + actCntSlot)) (fun i => x6.mem (aB + i))
          (fun u => x6.mem (apB + u)) (fun u => x6.mem (dB + u)) := by
        rw [hcnt6]
        refine ⟨hact_old.cnt_le, fun i hi => by
          have hav := hact_old.act_valid i hi
          rw [ha_eq i (lt_of_lt_of_le hi hact_old.cnt_le), hap_eq _ hav.1]
          refine ⟨hav.1, hav.2.1, ?_⟩
          by_cases huv : x.mem (aB + i) = v
          · rw [huv, md6]; omega
          · rw [hfm6 _ (hdisj_arr.1 _ hav.1 h hh_lt).1 (hdisj_arr.2.1 _ hav.1 _ hslot_lt).1
              (by omega)]
            exact hav.2.2,
          fun u hu => by
            rw [hap_eq u hu]
            by_cases huv : u = v
            · subst huv; rw [md6]
              exact ⟨fun h0 => by omega, fun _ => by
                obtain ⟨i, hi, hp, ha⟩ := (hact_old.pos_valid u hu).2 (by omega)
                exact ⟨i, hi, hp, (ha_eq i (lt_of_lt_of_le hi hact_old.cnt_le)).trans ha⟩⟩
            · rw [hfm6 _ (hdisj_arr.1 u hu h hh_lt).1 (hdisj_arr.2.1 u hu _ hslot_lt).1 (by omega)]
              exact ⟨(hact_old.pos_valid u hu).1, fun hpos => by
                obtain ⟨i, hi, hp, ha⟩ := (hact_old.pos_valid u hu).2 hpos
                exact ⟨i, hi, hp, (ha_eq i (lt_of_lt_of_le hi hact_old.cnt_le)).trans ha⟩⟩⟩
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
      (fun i hi =>
        (hdisj_arr.2.2.2 v hv_lt i hi).1) (hdisj_arr.2.2.2 v hv_lt v hv_lt).2.1).trans md6
  have hscv7 : x7.mem (scB + v) = x.mem (scB + v) :=
    hfm7 _ ((hdisj_hdr actCntSlot (by simp)).1 v hv_lt).2.2.2.symm
      (hdisj_arr.1 v hv_lt h hh_lt).2.2.2 (hdisj_arr.2.1 v hv_lt _ hslot_lt).2.2.2
      (hdisj_arr.2.2.2 v hv_lt v hv_lt).2.2.1.symm
      (fun i hi => (hdisj_arr.2.2.2 i hi v hv_lt).2.2.2.2.1.symm)
      (hdisj_arr.2.2.2 v hv_lt v hv_lt).2.2.2.2.2.symm
  obtain ⟨x8, e8, m8, b8, rv8, rr8⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 b7 hv7 (hfit_s degPtr (by simp)) (by rw [hpd7]; exact hf_d.of_le (by omega))
  rw [hpd7, hdv7] at rv8
  have hv8 : x8.regs vReg = v := (rr8 vReg hv_ne.1 hv_ne.2.1).trans hv7
  obtain ⟨x9, e9, m9, b9, rv9, rr9⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := scanPtr) (idxVal := v) (dst := rVal2) (idx := vReg)
    (by decide) hv_ne.1 b8 hv8 (hfit_s scanPtr (by simp))
    (by rw [m8, hpsc7]; exact hf_sc.of_le (by omega))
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
    · have hc : (Cond.lt rVal2 rVal).Holds x9 := by rw [Cond.holds_lt, rv9, hrv9]; exact hlt
      obtain ⟨y, e10, by_, rry, msc, fmy⟩ := exec_storeArr_step (w := w) (base := base)
        (ptrSlot := scanPtr) (idxVal := v) (val := d + 1) (idx := vReg) (src := rVal)
        hv_ne.1 (by decide) b9 hv9 hrv9 (hfit_s scanPtr (by simp))
        (by rw [m9, m8, hpsc7]; exact hf_sc.of_le (by omega))
      rw [m9, m8, hpsc7] at msc fmy
      exact ⟨y, (e10.branch_pos hc).mono (by omega), by_, fun i hi _ => rry i hi,
        msc.trans (Nat.max_eq_right (le_of_lt hlt)).symm, fmy⟩
    · have hnc : ¬(Cond.lt rVal2 rVal).Holds x9 := by rw [Cond.holds_lt, rv9, hrv9]; exact hlt
      have e10 := exec_noop_reg (w := w) rVal2 x9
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
        (fun i hi =>
          (hdisj_arr.1 i hi h hh_lt).2.1.symm) (hdisj_arr.1 v hv_lt h hh_lt).2.2.1.symm).trans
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
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      by_cases huv : u = v
      · subst huv; rw [hdv_y]; exact Nat.succ_le_of_lt hd_lt
      · rw [hd_other u hu huv]; exact hadj_old.deg_le u hu
    · intro u hu
      by_cases huv : u = v
      · subst huv; rw [hdv_y, hscv_y]; exact le_max_right _ _
      · rw [hd_other u hu huv, hsc_other u hu huv]; exact hadj_old.scan_ge u hu
    · intro u hu
      by_cases huv : u = v
      · subst huv; rw [hscv_y]; exact max_le (hadj_old.scan_le u hu) (Nat.succ_le_of_lt hd_lt)
      · rw [hsc_other u hu huv]; exact hadj_old.scan_le u hu
    · intro u hu p hp
      have hdu_le : y.mem (dB + u) ≤ betaScan := by
        by_cases huv : u = v
        · subst huv; rw [hdv_y]; exact Nat.succ_le_of_lt hd_lt
        · rw [hd_other u hu huv]; exact hadj_old.deg_le u hu
      have hup_lt : u * betaScan + p < cap * betaScan := by
        have h1' : (u + 1) * betaScan ≤ cap * betaScan := Nat.mul_le_mul_right _ hu
        have h2' : (u + 1) * betaScan = u * betaScan + betaScan := Nat.add_one_mul u betaScan
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (lt_of_lt_of_le hp hdu_le) _) (h2' ▸ h1')
      by_cases hcase : u = v ∧ p = d
      · rcases hcase with ⟨rfl, rfl⟩
        exact ⟨h, hh_lt, hadj_new_y, by simp, hend_h, hpos_h_y⟩
      · have hp_old : p < x.mem (dB + u) := by
          by_cases huv : u = v
          · subst huv; rw [hdv_y] at hp
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) (fun heq => hcase ⟨rfl, heq⟩)
          · rwa [hd_other u hu huv] at hp
        obtain ⟨k, hk_lt, hadj_k, hin_k, hend_k, hpos_k⟩ := hadj_old.adj_valid u hu p hp_old
        have hk_ne : k ≠ h := fun heq => by subst heq; exact absurd hin_k (by rw [hinH_old]; decide)
        have hidx_ne : u * betaScan + p ≠ v * betaScan + d := fun heq =>
          hcase (mul_add_inj (lt_of_lt_of_le hp_old (hadj_old.deg_le u hu)) hd_lt heq)
        exact ⟨k, hk_lt, (hadj_other _ hup_lt hidx_ne).trans hadj_k, by simp [hk_ne, hin_k],
          hend_k, (hpos_other k hk_lt hk_ne).trans hpos_k⟩
    · intro k hk_lt hin_k
      by_cases hkh : k = h
      · subst hkh; rw [hend_h, hpos_h_y, hdv_y, hadj_new_y]
        exact ⟨hv_lt, Nat.lt_succ_self d, rfl⟩
      · simp only [Function.update_of_ne hkh] at hin_k
        obtain ⟨he_lt, hp_lt, hadj_k⟩ := hadj_old.pos_valid k hk_lt hin_k
        have hpos_eq : y.mem (pB + k) = x.mem (pB + k) := hpos_other k hk_lt hkh
        have hidx_lt : endSelf k * betaScan + x.mem (pB + k) < cap * betaScan := by
          have h1' : (endSelf k + 1) * betaScan ≤ cap * betaScan := Nat.mul_le_mul_right _ he_lt
          have h2' : (endSelf k + 1) * betaScan = endSelf k * betaScan + betaScan :=
            Nat.add_one_mul _ _
          exact Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left (lt_of_lt_of_le hp_lt (hadj_old.deg_le _ he_lt)) _) (h2' ▸ h1')
        have hidx_ne : endSelf k * betaScan + x.mem (pB + k) ≠ v * betaScan + d := fun heq => by
          have ⟨hev, hpeq⟩ := mul_add_inj (lt_of_lt_of_le hp_lt (hadj_old.deg_le _ he_lt)) hd_lt heq
          rw [hev, hpeq] at hp_lt; exact Nat.lt_irrefl d hp_lt
        rw [hpos_eq, hadj_other _ hidx_lt hidx_ne]
        refine ⟨he_lt, ?_, hadj_k⟩
        by_cases hev : endSelf k = v
        · rw [hev, hdv_y]; rw [hev] at hp_lt; exact Nat.lt_succ_of_lt hp_lt
        · rw [hd_other _ he_lt hev]; exact hp_lt
  have hact_y : ActInv cap (y.mem (base + actCntSlot)) (fun i => y.mem (aB + i))
      (fun u => y.mem (apB + u)) (fun u => y.mem (dB + u)) := by
    have hcnt_eq : y.mem (base + actCntSlot) = x7.mem (base + actCntSlot) :=
      fmy _ ((hdisj_hdr actCntSlot (by simp)).1 v hv_lt).2.2.2
    have ha_eq : ∀ i < cap, y.mem (aB + i) = x7.mem (aB + i) := fun i hi =>
      fmy _ (hdisj_arr.2.2.2 i hi v hv_lt).2.2.2.2.1
    have hap_eq : ∀ u < cap, y.mem (apB + u) = x7.mem (apB + u) := fun u hu =>
      fmy _ (hdisj_arr.2.2.2 u hu v hv_lt).2.2.2.2.2
    have hd_eq6 : ∀ u < cap, y.mem (dB + u) = x6.mem (dB + u) := fun u hu =>
      (fmy _ (hdisj_arr.2.2.2 u hu v hv_lt).2.2.1).trans
        (fm7 _ ((hdisj_hdr actCntSlot (by simp)).1 u hu).1.symm
          (fun i hi => (hdisj_arr.2.2.2 u hu i hi).1) (hdisj_arr.2.2.2 u hu v hv_lt).2.1)
    rw [hcnt_eq]
    refine ⟨hact7.cnt_le, fun i hi => by
      have hav := hact7.act_valid i hi
      rw [ha_eq i (lt_of_lt_of_le hi hact7.cnt_le), hap_eq _ hav.1, hd_eq6 _ hav.1]; exact hav,
      fun u hu => by
        rw [hap_eq u hu, hd_eq6 u hu]
        exact ⟨(hact7.pos_valid u hu).1, fun hpos => by
          obtain ⟨i, hi, hp, ha⟩ := (hact7.pos_valid u hu).2 hpos
          exact ⟨i, hi, hp, (ha_eq i (lt_of_lt_of_le hi hact7.cnt_le)).trans ha⟩⟩⟩
  refine ⟨y, he_exec, by_, fun i hi1 hi2 hi3 hi4 => by
      exact (rry i hi1 hi3).trans ((rr9 i hi1 hi3).trans ((rr8 i hi1 hi2).trans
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
  have hlast_slot_lt : v * betaScan + d' < cap * betaScan := by
    have h1' : (v + 1) * betaScan ≤ cap * betaScan := Nat.mul_le_mul_right _ hv_lt
    have h2' : (v + 1) * betaScan = v * betaScan + betaScan := by ring
    omega
  have hp_slot_lt : v * betaScan + p < cap * betaScan := by
    have h1' : (v + 1) * betaScan ≤ cap * betaScan := Nat.mul_le_mul_right _ hv_lt
    have h2' : (v + 1) * betaScan = v * betaScan + betaScan := by ring
    omega
  obtain ⟨hLast, hhLast_lt, hadj_last, hin_last, hend_last, hpos_last⟩ :=
    hadj_old.adj_valid v hv_lt d' (by omega)
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 hb hv_reg (hfit_s degPtr
      (by simp)) (by rw [hpd]; exact hf_d.of_le (by omega))
  rw [hpd] at rv1
  have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide)).trans h1
  have e2 : ExecWithin w (ram[ rVal ← rVal - rOne ] : Code .standard 48) x1
      (x1.set rVal d') 1 := by
    refine WP.execWithin ?_
    have hf : Fits w d' := hf_b1.of_le (by omega)
    wram_exec [rv1, h1_1, hf]; rfl
  have hv2 : (x1.set rVal d').regs vReg = v := by
    simp only [Data.set, Function.update_of_ne hv_ne.2.1]
    exact (rr1 vReg hv_ne.1 hv_ne.2.1).trans hv_reg
  obtain ⟨x3, e3, b3, rr3, md3, fm3⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (val := d') (idx := vReg) (src := rVal)
    (x := x1.set rVal d') hv_ne.1 (by decide) (by wram_simp [b1]) hv2 (by wram_simp)
    (hfit_s degPtr (by simp)) (by rw [Data.set_mem, m1, hpd]; exact hf_d.of_le (by omega))
  rw [Data.set_mem, m1, hpd] at md3 fm3
  have hh3 : x3.regs rH = h := by
    rw [rr3 rH (by decide)]; simp only [Data.set, Function.update_of_ne (show rH ≠ rVal by decide)]
    exact (rr1 rH (by decide) (by decide)).trans hh_reg
  have hpp3 : x3.mem (base + posPtr) = pB :=
    (fm3 _ ((hdisj_hdr posPtr (by simp)).1 v hv_lt).1).trans hpp
  obtain ⟨x4, e4, m4, b4, rv4, rr4⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := h) (dst := rVal2) (idx := rH)
    (by decide) (by decide) b3 hh3 (hfit_s posPtr (by simp))
    (by rw [hpp3]; exact hf_p.of_le (by omega))
  rw [hpp3, fm3 _ (hdisj_arr.1 v hv_lt h hh_lt).1.symm] at rv4
  have hv4 : x4.regs vReg = v := (rr4 vReg hv_ne.1 hv_ne.2.2.1).trans ((rr3 vReg hv_ne.1).trans hv2)
  have hbs4 : x4.regs rBetaScan = betaScan := by
    rw [rr4 rBetaScan (by decide) (by decide), rr3 rBetaScan (by decide)]
    simp only [Data.set, Function.update_of_ne (show rBetaScan ≠ rVal by decide)]
    exact (rr1 rBetaScan (by decide) (by decide)).trans hbs_reg
  have hrv4 : x4.regs rVal = d' :=
    (rr4 rVal (by decide) (by decide)).trans ((rr3 rVal (by decide)).trans (by wram_simp))
  have e5 : ExecWithin w (ram[ rVal3 ← vReg * rBetaScan; rTmp1 ← rVal3 + rVal ] : Code .standard 48)
      x4 ((x4.set rVal3 (v * betaScan)).set rTmp1 (v * betaScan + d')) 2 := by
    refine WP.execWithin ?_
    have hf1 : Fits w (v * betaScan) := hf_adj.of_le (by omega)
    have hf2 : Fits w (v * betaScan + d') := hf_adj.of_le (by omega)
    wram_exec [hv4, hbs4, hrv4, hf1, hf2]; rfl
  let x5 := (x4.set rVal3 (v * betaScan)).set rTmp1 (v * betaScan + d')
  have hpadj5 : x5.mem (base + adjPtr) = adjB :=
    (congrFun m4 _).trans ((fm3 _ ((hdisj_hdr adjPtr (by simp)).1 v hv_lt).1).trans hpadj)
  obtain ⟨x6, e6, m6, b6, rv6, rr6⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := adjPtr) (idxVal := v * betaScan + d') (dst := rVal4) (idx := rTmp1)
    (x := x5) (by decide) (by decide) (by wram_simp [x5, b4]) (by wram_simp [x5])
    (hfit_s adjPtr (by simp)) (by rw [hpadj5]; exact hf_adj.of_le (by omega))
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
    have hf : Fits w (v * betaScan + p) := hf_adj.of_le (by omega)
    wram_exec [hrv3_6, hrv2_6, hf]; rfl
  have hpadj7 : (x6.set rTmp1 (v * betaScan + p)).mem (base + adjPtr) = adjB :=
    (congrFun m6 _).trans hpadj5
  obtain ⟨x8, e8, b8, rr8, madj8, fm8⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := adjPtr) (idxVal := v * betaScan + p) (val := hLast + 1) (idx := rTmp1) (src :=
      rVal4)
    (x :=
      x6.set rTmp1 (v * betaScan + p)) (by decide) (by decide) (by wram_simp [b6]) (by wram_simp)
    (by wram_simp [rv6]) (hfit_s adjPtr (by simp)) (by rw [hpadj7]; exact hf_adj.of_le (by omega))
  rw [hpadj7] at madj8 fm8
  have hrv4_8 : x8.regs rVal4 = hLast + 1 := (rr8 rVal4 (by decide)).trans (by wram_simp [rv6])
  have h1_8 : x8.regs rOne = 1 := by
    rw [rr8 rOne (by decide)]
    simp only [Data.set, Function.update_of_ne (show rOne ≠ rTmp1 by decide)]
    rw [rr6 rOne (by decide) (by decide)]; dsimp only [x5]
    simp only [Data.set, Function.update_of_ne (show rOne ≠ rTmp1 by decide),
      Function.update_of_ne (show rOne ≠ rVal3 by decide)]
    rw [rr4 rOne (by decide) (by decide), rr3 rOne (by decide)]
    simp only [Data.set, Function.update_of_ne (show rOne ≠ rVal by decide)]; exact h1_1
  have e9 : ExecWithin w (ram[ rVal4 ← rVal4 - rOne ] : Code .standard 48) x8
      (x8.set rVal4 hLast) 1 := by
    refine WP.execWithin ?_
    have hf : Fits w hLast := hf_p.of_le (by omega)
    wram_exec [hrv4_8, h1_8, hf]; simp
  have hrv2_9 : (x8.set rVal4 hLast).regs rVal2 = p := by
    simp only [Data.set, Function.update_of_ne (show rVal2 ≠ rVal4 by decide)]
    rw [rr8 rVal2 (by decide)]
    simp only [Data.set, Function.update_of_ne (show rVal2 ≠ rTmp1 by decide)]
    exact hrv2_6
  have hpp9 : (x8.set rVal4 hLast).mem (base + posPtr) = pB :=
    (fm8 _ ((hdisj_hdr posPtr (by simp)).2.2 _ hp_slot_lt)).trans
      ((congrFun m6 _).trans ((congrFun m4 _).trans hpp3))
  obtain ⟨x10, e10, b10, rr10, mp10, fm10⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := hLast) (val := p) (idx := rVal4) (src := rVal2)
    (x := x8.set rVal4 hLast) (by decide) (by decide) (by wram_simp [b8]) (by wram_simp) hrv2_9
    (hfit_s posPtr (by simp)) (by rw [hpp9]; exact hf_p.of_le (by omega))
  rw [hpp9] at mp10 fm10
  have hfm10 : ∀ a, a ≠ dB + v → a ≠ adjB + (v * betaScan + p) → a ≠ pB + hLast →
      x10.mem a = x.mem a := fun a h1' h2' h3' =>
    (fm10 a h3').trans ((fm8 a h2').trans ((congrFun m6 a).trans ((congrFun m4 a).trans
      (fm3 a h1'))))
  have hrr10 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 → i ≠ rTmp1 →
      x10.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' => by
    rw [rr10 i h1']; simp only [Data.set, Function.update_of_ne h5']
    rw [rr8 i h1']; simp only [Data.set, Function.update_of_ne h6']
    rw [rr6 i h1' h5']; dsimp only [x5]
    simp only [Data.set, Function.update_of_ne h6', Function.update_of_ne h4']
    rw [rr4 i h1' h3', rr3 i h1']; simp only [Data.set, Function.update_of_ne h2']
    exact rr1 i h1' h2'
  have hrv10 : x10.regs rVal = d' := by
    rw [rr10 rVal (by decide)]
    simp only [Data.set, Function.update_of_ne (show rVal ≠ rVal4 by decide)]
    rw [rr8 rVal (by decide)]
    simp only [Data.set, Function.update_of_ne (show rVal ≠ rTmp1 by decide)]
    rw [rr6 rVal (by decide) (by decide)]; dsimp only [x5]
    simp only [Data.set, Function.update_of_ne (show rVal ≠ rTmp1 by decide),
      Function.update_of_ne (show rVal ≠ rVal3 by decide)]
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
          (fun u => x10.mem (apB + u)) (fun u => if u = v then 1 else x10.mem (dB + u)) := by
        rw [hcnt10]
        have hdeq : ∀ u < cap,
          (if u = v then 1 else x10.mem (dB + u)) = x.mem (dB + u) := fun u hu => by
          by_cases huv : u = v
          · subst huv; simp [← hd_def, hd_eq1]
          · simp only [huv, ↓reduceIte]; exact hd_other10 u hu huv
        refine ⟨hact_old.cnt_le, fun i hi => by
          have hav := hact_old.act_valid i hi
          rw [ha_eq i (lt_of_lt_of_le hi hact_old.cnt_le), hap_eq _ hav.1, hdeq _ hav.1]; exact hav,
          fun u hu => by
            rw [hap_eq u hu, hdeq u hu]
            exact ⟨(hact_old.pos_valid u hu).1, fun hpos => by
              obtain ⟨i, hi, hp, ha⟩ := (hact_old.pos_valid u hu).2 hpos
              exact ⟨i, hi, hp, (ha_eq i (lt_of_lt_of_le hi hact_old.cnt_le)).trans ha⟩⟩⟩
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
    · have hnc : ¬(Cond.eq rVal rZero).Holds x10 := by rw [Cond.holds_eq, hrv10, h0_10]; omega
      have e11 := exec_noop_reg (w := w) rVal x10
      have hact_y : ActInv cap (x10.mem (base + actCntSlot)) (fun i => x10.mem (aB + i))
          (fun u => x10.mem (apB + u)) (fun u => x10.mem (dB + u)) := by
        rw [hcnt10]
        refine ⟨hact_old.cnt_le, fun i hi => by
          have hav := hact_old.act_valid i hi
          rw [ha_eq i (lt_of_lt_of_le hi hact_old.cnt_le), hap_eq _ hav.1]
          refine ⟨hav.1, hav.2.1, ?_⟩
          by_cases huv : x.mem (aB + i) = v
          · rw [huv, hdv10]; omega
          · rw [hd_other10 _ hav.1 huv]; exact hav.2.2,
          fun u hu => by
            rw [hap_eq u hu]
            by_cases huv : u = v
            · subst huv; rw [hdv10]
              exact ⟨fun h0 => by omega, fun _ => by
                obtain ⟨i, hi, hp, ha⟩ := (hact_old.pos_valid u hu).2 (by omega)
                exact ⟨i, hi, hp, (ha_eq i (lt_of_lt_of_le hi hact_old.cnt_le)).trans ha⟩⟩
            · rw [hd_other10 u hu huv]
              exact ⟨(hact_old.pos_valid u hu).1, fun hpos => by
                obtain ⟨i, hi, hp, ha⟩ := (hact_old.pos_valid u hu).2 hpos
                exact ⟨i, hi, hp, (ha_eq i (lt_of_lt_of_le hi hact_old.cnt_le)).trans ha⟩⟩⟩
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
    ⟨hact_y10.cnt_le, fun i hi => by
      have hav := hact_y10.act_valid i hi; rw [hd_eq10 _ hav.1]; exact hav,
      fun u hu => by rw [hd_eq10 u hu]; exact hact_y10.pos_valid u hu⟩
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
      (fun u => y.mem (dB + u)) (fun u => y.mem (scB + u)) endSelf (Function.update inH h 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      by_cases huv : u = v
      · subst huv; rw [hdv_y]; omega
      · rw [hd_other u hu huv]; exact hadj_old.deg_le u hu
    · intro u hu
      rw [hsc_eq u hu]
      by_cases huv : u = v
      · subst huv; rw [hdv_y]; have := hadj_old.scan_ge u hu; omega
      · rw [hd_other u hu huv]; exact hadj_old.scan_ge u hu
    · intro u hu; rw [hsc_eq u hu]; exact hadj_old.scan_le u hu
    · intro u hu q hq
      have hq_old : q < x.mem (dB + u) := by
        by_cases huv : u = v
        · subst huv; rw [hdv_y] at hq; omega
        · rwa [hd_other u hu huv] at hq
      have huq_lt : u * betaScan + q < cap * betaScan := by
        have h1' : (u + 1) * betaScan ≤ cap * betaScan := Nat.mul_le_mul_right _ hu
        have h2' : (u + 1) * betaScan = u * betaScan + betaScan := by ring
        have hqb : q < betaScan := lt_of_lt_of_le hq_old (hadj_old.deg_le u hu)
        omega
      by_cases hcase : u = v ∧ q = p
      · rcases hcase with ⟨rfl, rfl⟩
        have hlast_ne_h : hLast ≠ h := by
          intro heq; subst heq; rw [hdv_y] at hq; omega
        exact ⟨hLast, hhLast_lt, hadj_vp_y, by simp [hlast_ne_h, hin_last], hend_last, hpos_last_y⟩
      · have hidx_ne : u * betaScan + q ≠ v * betaScan + p := fun heq =>
          hcase (mul_add_inj (lt_of_lt_of_le hq_old (hadj_old.deg_le u hu))
            (lt_of_lt_of_le hpos_h.2.1 hd_le_b) heq)
        obtain ⟨k, hk_lt, hadj_k, hin_k, hend_k, hpos_k⟩ := hadj_old.adj_valid u hu q hq_old
        have hk_ne_h : k ≠ h := fun heq => by
          subst heq; exact hcase ⟨hend_k.symm.trans hend_h, hpos_k.symm⟩
        have hk_ne_last : k ≠ hLast := fun heq => by
          subst heq
          have huv : u = v := hend_k.symm.trans hend_last
          subst huv; rw [hdv_y] at hq; omega
        exact ⟨k, hk_lt, (hadj_other _ huq_lt hidx_ne).trans hadj_k, by simp [hk_ne_h, hin_k],
          hend_k, (hpos_other k hk_lt hk_ne_last).trans hpos_k⟩
    · intro k hk_lt hin_k
      have hk_ne_h : k ≠ h := fun heq => by subst heq; simp at hin_k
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
        have hpos_k : y.mem (pB + k) = x.mem (pB + k) := hpos_other k hk_lt hkl
        have hidx_lt : endSelf k * betaScan + x.mem (pB + k) < cap * betaScan := by
          have h1' : (endSelf k + 1) * betaScan ≤ cap * betaScan := Nat.mul_le_mul_right _ he_lt
          have h2' : (endSelf k + 1) * betaScan = endSelf k * betaScan + betaScan := by ring
          have hpb : x.mem (pB + k) < betaScan := lt_of_lt_of_le hp_lt (hadj_old.deg_le _ he_lt)
          omega
        have hidx_ne : endSelf k * betaScan + x.mem (pB + k) ≠ v * betaScan + p := by
          intro heq
          have : k + 1 = h + 1 := by rw [← hadj_k, heq, hpos_h.2.2]
          exact hk_ne_h (by omega)
        rw [hpos_k, hadj_other _ hidx_lt hidx_ne]
        refine ⟨he_lt, ?_, hadj_k⟩
        by_cases hev : endSelf k = v
        · rw [hev, hdv_y]; rw [hev] at hp_lt
          have hp_ne_d' : x.mem (pB + k) ≠ d' := fun heq => by
            have : k + 1 = hLast + 1 := by rw [← hadj_k, hev, heq, hadj_last]
            exact hkl (by omega)
          omega
        · rw [hd_other _ he_lt hev]; exact hp_lt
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
    exact ⟨by rw [h1]; exact u.isLt, by rw [h1]; exact h2, by rw [h1]; exact h3⟩
  pos_valid u hu := hs.actLPos_valid ⟨u, hu⟩

private theorem SubgraphInv.actRight {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    ActInv P.nR (mem (base + sActRCnt)) (fun i => mem (aActR P base + i))
      (fun v => mem (aActRPos P base + v)) (fun v => mem (aDegHR P base + v)) where
  cnt_le := hs.actRCnt_le
  act_valid i hi := by
    obtain ⟨v, h1, h2, h3⟩ := hs.actR_valid i hi
    exact ⟨by rw [h1]; exact v.isLt, by rw [h1]; exact h2, by rw [h1]; exact h3⟩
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
    (by decide) hv_ne.1 hb hv_reg hf_sc (by rw [hpsc]; exact ha_sc.of_le (by omega))
  rw [hpsc] at rv1
  have hv1 : x1.regs vReg = v := (rr1 vReg hv_ne.1 hv_ne.2.1).trans hv_reg
  obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (dst := rVal2) (idx := vReg)
    (by decide) hv_ne.1 b1 hv1 hf_d (by rw [m1, hpd]; exact ha_d.of_le (by omega))
  rw [m1, hpd] at rv2
  have hrv1_2 : x2.regs rVal = x.mem (scB + v) := (rr2 rVal (by decide) (by decide)).trans rv1
  have e3 : ExecWithin w (ram[ rVal ← rVal - rVal2 ] : Code .standard 48) x2
      (x2.set rVal (x.mem (scB + v) - x.mem (dB + v))) 1 := by
    refine WP.execWithin ?_; wram_exec [hrv1_2, rv2, hfit_diff]; rfl
  let x3 := x2.set rVal (x.mem (scB + v) - x.mem (dB + v))
  have hg3 : x3.regs rGamma = gamma := by
    dsimp only [x3]; simp only [Data.set, Function.update_of_ne (show rGamma ≠ rVal by decide)]
    exact (rr2 rGamma (by decide) (by decide)).trans ((rr1 rGamma
      (by decide) (by decide)).trans hg_reg)
  have hm3 : x3.mem = x.mem := m2.trans m1
  by_cases hgt : gamma < x.mem (scB + v) - x.mem (dB + v)
  · have hc : (Cond.lt rGamma rVal).Holds x3 := by rw [Cond.holds_lt, hg3]; simpa [x3] using hgt
    have hv3 : x3.regs vReg = v := by
      dsimp only [x3]; simp only [Data.set, Function.update_of_ne hv_ne.2.1]
      exact (rr2 vReg hv_ne.1 hv_ne.2.2.1).trans hv1
    have h0_3 : x3.regs rZero = 0 := by
      dsimp only [x3]; simp only [Data.set, Function.update_of_ne (show rZero ≠ rVal by decide)]
      exact (rr2 rZero (by decide) (by decide)).trans ((rr1 rZero (by decide) (by decide)).trans h0)
    have h1_3 : x3.regs rOne = 1 := by
      dsimp only [x3]; simp only [Data.set, Function.update_of_ne (show rOne ≠ rVal by decide)]
      exact (rr2 rOne (by decide) (by decide)).trans ((rr1 rOne (by decide) (by decide)).trans h1)
    obtain ⟨y, e4, by_, rry, hsy, hfv1, hlen_le, fmy⟩ := exec_pushStackCode (w := w) (base := base)
      (flagPtrSlot := flagPtr) (stackPtrSlot := stackPtr) (lenSlot := lenSlot) (cap := cap) (v := v)
      (sBase := sB) (fBase := fB) (vReg := vReg)
      ⟨hv_ne.1, hv_ne.2.1, hv_ne.2.2.2.1, hv_ne.2.2.2.2.1, hv_ne.2.2.2.2.2.1⟩
      (by wram_simp [x3, b2]) h0_3 h1_3 hv3 hv_lt (hm3 ▸ hps) (hm3 ▸ hpf)
      hdisj_sf hdisj_len hdisj_ptrs (hm3 ▸ hs) ⟨hf_f, hf_s, hf_l⟩ ⟨ha_f, ha_s⟩
    rw [hm3] at hlen_le fmy
    refine ⟨y, (e1.seq (e2.seq (e3.seq (e4.branch_pos hc)))).mono (by omega), by_,
      fun i hi1 hi2 hi3 => by
        rw [rry i hi1 hi2]; dsimp only [x3]; simp only [Data.set, Function.update_of_ne hi2]
        exact (rr2 i hi1 hi3).trans (rr1 i hi1 hi2),
      hsy, fun _ => hfv1, fun _ => hfv1, hlen_le, fmy⟩
  · have hnc : ¬(Cond.lt rGamma rVal).Holds x3 := by rw [Cond.holds_lt, hg3]; simpa [x3] using hgt
    have e4 := exec_noop_reg (w := w) rVal x3
    refine ⟨x3, (e1.seq (e2.seq (e3.seq (e4.branch_neg hnc)))).mono (by omega),
      by wram_simp [x3, b2], fun i hi1 hi2 hi3 => by
        dsimp only [x3]; simp only [Data.set, Function.update_of_ne hi2]
        exact (rr2 i hi1 hi3).trans (rr1 i hi1 hi2),
      hm3 ▸ hs, fun hc => absurd hc hgt, fun h1' => by rw [hm3]; exact h1',
      by rw [hm3]; omega, fun _ _ _ _ => congrFun hm3 _⟩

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
    fun s hs => hf _ (by unfold MaintMod; rcases hs with h | ⟨h1, h2⟩ <;> edcs_addr)
  exact ⟨(heq 0 (by omega)).trans hh.hNL, (heq 1 (by omega)).trans hh.hNR,
    (heq 2 (by omega)).trans hh.hMaxE, (heq 3 (by omega)).trans hh.hBeta,
    (heq 4 (by omega)).trans hh.hBetaScan, (heq 5 (by omega)).trans hh.hGamma,
    (heq 6 (by omega)).trans hh.hPhasesK, (heq 7 (by omega)).trans hh.hEpochR,
    fun s h1 h2 => (heq s (Or.inr ⟨h1, h2⟩)).trans (hh.hPtr s h1 h2)⟩

/-- `MaintFrame` preserves the graph handle-pool and adjacency-list invariant `PoolInv`. -/
theorem MaintFrame.pool {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hf : MaintFrame P base mem mem') (hp : PoolInv P base mem) : PoolInv P base mem' := by
  refine hp.of_eq ⟨hf _ (by unfold MaintMod; edcs_addr), hf _ (by unfold MaintMod; edcs_addr),
    hf _ (by unfold MaintMod; edcs_addr)⟩ (fun h => ?_)
    (fun u => hf _ (by unfold MaintMod; have := u.isLt; edcs_addr))
    (fun v => hf _ (by unfold MaintMod; have := v.isLt; edcs_addr))
  have hh := h.isLt
  exact ⟨hf _ (by unfold MaintMod; edcs_addr), hf _ (by unfold MaintMod; edcs_addr),
    hf _ (by unfold MaintMod; edcs_addr), hf _ (by unfold MaintMod; edcs_addr),
    hf _ (by unfold MaintMod; edcs_addr), hf _ (by unfold MaintMod; edcs_addr),
    hf _ (by unfold MaintMod; edcs_addr), hf _ (by unfold MaintMod; edcs_addr)⟩

/-- `MaintFrame` leaves all memory addresses outside the allocated block `[base, base + P.space)`
unchanged. -/
theorem MaintFrame.outside {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hf : MaintFrame P base mem mem') {a : ℕ}
    (ha : ¬Block.Owns { base := base, length := P.space } a) : mem' a = mem a := by
  refine hf a (fun hm => ha ?_)
  have h2lb : 2 * P.nL * P.betaScan = 2 * (P.nL * P.betaScan) := by ring
  simp only [Block.Owns]
  dsimp only [MaintMod, aInH, aPosHL, aPosHR, aDegHL, aMatchL, aOvStackL, aRightBase,
    aDegHR, aMatchR, aOvStackR, aHK, aAdjHR, aAdjHL, aLeftBase] at hm
  rcases hm with h | h | h | h | h | h | h <;> edcs_addr

private theorem edcs_fit_all {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base)) :
    (∀ s ≤ 57, Fits w (base + s)) ∧
    Fits w (aDegHL P base + P.nL) ∧ Fits w (aPosHL P base + P.maxEdges) ∧
    Fits w (aAdjHL P base + P.nL * P.betaScan) ∧ Fits w (aActL P base + P.nL) ∧
    Fits w (aActLPos P base + P.nL) ∧ Fits w (aScanDegL P base + P.nL) ∧
    Fits w (aOvStackL P base + P.nL) ∧ Fits w (aInOvL P base + P.nL) ∧
    Fits w (aScStackL P base + P.nL) ∧ Fits w (aInScL P base + P.nL) ∧
    Fits w (aDegHR P base + P.nR) ∧ Fits w (aPosHR P base + P.maxEdges) ∧
    Fits w (aAdjHR P base + P.nR * P.betaScan) ∧ Fits w (aActR P base + P.nR) ∧
    Fits w (aActRPos P base + P.nR) ∧ Fits w (aScanDegR P base + P.nR) ∧
    Fits w (aOvStackR P base + P.nR) ∧ Fits w (aInOvR P base + P.nR) ∧
    Fits w (aScStackR P base + P.nR) ∧ Fits w (aInScR P base + P.nR) ∧
    Fits w (aInH P base + P.maxEdges) ∧ Fits w (P.maxEdges + 1) ∧ Fits w (P.betaScan + 1) := by
  have h2lb : 2 * P.nL * P.betaScan = 2 * (P.nL * P.betaScan) := by ring
  have hbeta := P.hBeta
  exact ⟨fun s hs => hw.of_le (by edcs_addr),
   hw.of_le (by edcs_addr), hw.of_le (by edcs_addr), hw.of_le (by edcs_addr),
   hw.of_le (by edcs_addr), hw.of_le (by edcs_addr), hw.of_le (by edcs_addr),
   hw.of_le (by edcs_addr), hw.of_le (by edcs_addr), hw.of_le (by edcs_addr),
   hw.of_le (by edcs_addr), hw.of_le (by edcs_addr), hw.of_le (by edcs_addr),
   hw.of_le (by edcs_addr), hw.of_le (by edcs_addr), hw.of_le (by edcs_addr),
   hw.of_le (by edcs_addr), hw.of_le (by edcs_addr), hw.of_le (by edcs_addr),
   hw.of_le (by edcs_addr), hw.of_le (by edcs_addr), hw.of_le (by edcs_addr),
   hw.of_le (by edcs_addr), hw.of_le (by edcs_addr)⟩

private theorem ne_of_out {a lo hi x : ℕ} (h : a < lo ∨ hi ≤ a) (h1 : lo ≤ x) (h2 : x < hi) :
    a ≠ x := by omega

private theorem StackInv.of_eq {cap len len' : ℕ} {s s' f f' : ℕ → ℕ}
    (h : StackInv cap len s f) (hl : len' = len)
    (hs : ∀ i < cap, s' i = s i) (hf : ∀ u < cap, f' u = f u) : StackInv cap len' s' f' where
  len_le := hl ▸ h.len_le
  mem_valid i hi := by
    rw [hl] at hi; have hm := h.mem_valid i hi
    rw [hs i (lt_of_lt_of_le hi h.len_le), hf _ hm.1]; exact hm
  nodup i j hi hj := by
    rw [hl] at hi hj
    rw [hs i (lt_of_lt_of_le hi h.len_le), hs j (lt_of_lt_of_le hj h.len_le)]
    exact h.nodup i j hi hj
  flag_iff u hu := by
    rw [hl, hf u hu]
    exact ⟨(h.flag_iff u hu).1, (h.flag_iff u hu).2.trans
      ⟨fun ⟨i, hi, h'⟩ => ⟨i, hi, (hs i (lt_of_lt_of_le hi h.len_le)).trans h'⟩,
       fun ⟨i, hi, h'⟩ => ⟨i, hi, (hs i (lt_of_lt_of_le hi h.len_le)).symm.trans h'⟩⟩⟩

private theorem ActInv.of_eq {cap cnt cnt' : ℕ} {a a' p p' d d' : ℕ → ℕ}
    (h : ActInv cap cnt a p d) (hc : cnt' = cnt)
    (ha : ∀ i < cap, a' i = a i) (hp : ∀ u < cap, p' u = p u)
    (hd : ∀ u < cap, d' u = d u) : ActInv cap cnt' a' p' d' where
  cnt_le := hc ▸ h.cnt_le
  act_valid i hi := by
    rw [hc] at hi; have hv := h.act_valid i hi
    rw [ha i (lt_of_lt_of_le hi h.cnt_le), hp _ hv.1, hd _ hv.1]; exact hv
  pos_valid u hu := by
    rw [hp u hu, hd u hu]
    exact ⟨(h.pos_valid u hu).1, fun hpos => by
      obtain ⟨i, hi, h1, h2⟩ := (h.pos_valid u hu).2 hpos
      exact ⟨i, hc ▸ hi, h1, (ha i (lt_of_lt_of_le hi h.cnt_le)).trans h2⟩⟩

private theorem AdjSideInv.of_eq {cap maxE bs : ℕ} {aj aj' p p' d d' sc sc' e e' ih ih' : ℕ → ℕ}
    (h : AdjSideInv cap maxE bs aj p d sc e ih)
    (haj : ∀ t < cap * bs, aj' t = aj t) (hp : ∀ k < maxE, p' k = p k)
    (hd : ∀ u < cap, d' u = d u) (hsc : ∀ u < cap, sc' u = sc u)
    (he : ∀ k < maxE, e' k = e k) (hih : ∀ k < maxE, ih' k = ih k) :
    AdjSideInv cap maxE bs aj' p' d' sc' e' ih' where
  deg_le u hu := (hd u hu).symm ▸ h.deg_le u hu
  scan_ge u hu := by rw [hd u hu, hsc u hu]; exact h.scan_ge u hu
  scan_le u hu := (hsc u hu).symm ▸ h.scan_le u hu
  adj_valid u hu q hq := by
    rw [hd u hu] at hq
    obtain ⟨k, hk, h1, h2, h3, h4⟩ := h.adj_valid u hu q hq
    have hlt : u * bs + q < cap * bs := by
      have h1' : (u + 1) * bs ≤ cap * bs := Nat.mul_le_mul_right bs hu
      have h2' : (u + 1) * bs = u * bs + bs := Nat.add_one_mul u bs
      have h3' := lt_of_lt_of_le hq (h.deg_le u hu); omega
    exact ⟨k, hk, (haj _ hlt).trans h1, (hih k hk).trans h2, (he k hk).trans h3, (hp k hk).trans h4⟩
  pos_valid k hk hkin := by
    rw [hih k hk] at hkin
    obtain ⟨he1, he2, he3⟩ := h.pos_valid k hk hkin
    have hlt : e k * bs + p k < cap * bs := by
      have h1' : (e k + 1) * bs ≤ cap * bs := Nat.mul_le_mul_right bs he1
      have h2' : (e k + 1) * bs = e k * bs + bs := Nat.add_one_mul (e k) bs
      have h3' := lt_of_lt_of_le he2 (h.deg_le _ he1); omega
    rw [he k hk, hp k hk, hd _ he1, haj _ hlt]
    exact ⟨he1, he2, he3⟩

private theorem sum_deg_sq_inc {n a v : ℕ} {mx my : ℕ → ℕ}
    (hv : v < n) (hdv : my (a + v) = mx (a + v) + 1)
    (hdo : ∀ i < n, i ≠ v → my (a + i) = mx (a + i)) :
    ∑ i : Fin n, (my (a + i.val)) ^ 2 =
      (∑ i : Fin n, (mx (a + i.val)) ^ 2) + (2 * mx (a + v) + 1) := by
  have heq : (∑ i : Fin n, (my (a + i.val)) ^ 2) =
      ∑ i : Fin n, (if i = ⟨v, hv⟩ then mx (a + v) + 1 else mx (a + i.val)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      by_cases h' : i = ⟨v, hv⟩
      · subst h'; simp [hdv]
      · simp [h', hdo i.val i.isLt (fun hc => h' (Fin.ext hc))]
  rw [heq]; exact sum_update_inc_sq (fun i : Fin n => mx (a + i.val)) ⟨v, hv⟩

private theorem sum_deg_sq_dec {n a v : ℕ} {mx my : ℕ → ℕ}
    (hv : v < n) (hd_pos : 1 ≤ mx (a + v)) (hdv : my (a + v) = mx (a + v) - 1)
    (hdo : ∀ i < n, i ≠ v → my (a + i) = mx (a + i)) :
    (∑ i : Fin n, (my (a + i.val)) ^ 2) + (2 * mx (a + v) - 1) =
      ∑ i : Fin n, (mx (a + i.val)) ^ 2 := by
  have heq : (∑ i : Fin n, (my (a + i.val)) ^ 2) =
      ∑ i : Fin n, (if i = ⟨v, hv⟩ then mx (a + v) - 1 else mx (a + i.val)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      by_cases h' : i = ⟨v, hv⟩
      · subst h'; simp [hdv]
      · simp [h', hdo i.val i.isLt (fun hc => h' (Fin.ext hc))]
  rw [heq]; exact sum_update_dec_sq (fun i : Fin n => mx (a + i.val)) ⟨v, hv⟩ hd_pos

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
      · subst h'; simp [hsc v hv, hdv]
      · simp [h', hsc i.val i.isLt, hdo i.val i.isLt (fun hc => h' (Fin.ext hc))]
  have hsat := sum_update_at
    (fun i : Fin n => mx (aSc + i.val) - mx (aD + i.val)) ⟨v, hv⟩
    (mx (aSc + v) - (mx (aD + v) - 1))
  dsimp only at hsat; omega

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
    have := P.hBeta; omega
  have hk_drop := Nat.mul_le_mul_left P.kFlip hphi_drop
  rw [Nat.mul_add] at hk_drop
  have hk_ge := kFlip_mul_deltaGap_ge_add P
  have hsc_le := Nat.mul_le_mul_left P.cSc (Nat.add_le_add hscL_sum hscR_sum)
  have hov_le : P.cOv * (my (base + sOvLLen) + my (base + sOvRLen)) ≤
      P.cOv * (mx (base + sOvLLen) + mx (base + sOvRLen)) + 2 * P.cOv := by
    calc P.cOv * (my (base + sOvLLen) + my (base + sOvRLen))
        ≤ P.cOv * (mx (base + sOvLLen) + mx (base + sOvRLen) + 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = P.cOv * (mx (base + sOvLLen) + mx (base + sOvRLen)) + 2 * P.cOv := by ring
  unfold memPotMaint; rw [hscLL, hscRL]; omega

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
  constructor
  · intro hsum_gt
    have hphi_drop : ((P.beta + P.betaScan) * (my (base + sNumG) - my (base + sNumH)) +
        (∑ u' : Fin P.nL, (my (aDegHL P base + u'.val)) ^ 2) +
        (∑ v' : Fin P.nR, (my (aDegHR P base + v'.val)) ^ 2)) + P.deltaGap ≤
        (P.beta + P.betaScan) * (mx (base + sNumG) - mx (base + sNumH)) +
        (∑ u' : Fin P.nL, (mx (aDegHL P base + u'.val)) ^ 2) +
        (∑ v' : Fin P.nR, (mx (aDegHR P base + v'.val)) ^ 2) := by
      rw [hnumG, hnumH]
      have hsub : mx (base + sNumG) - (mx (base + sNumH) - 1) =
          (mx (base + sNumG) - mx (base + sNumH)) + 1 := by omega
      rw [hsub, Nat.mul_add, Nat.mul_one]
      have hdg : P.deltaGap = P.beta - P.betaScan := rfl
      have := P.hBeta; omega
    have hk_drop := Nat.mul_le_mul_left P.kFlip hphi_drop
    rw [Nat.mul_add] at hk_drop
    have hk_ge := kFlip_mul_deltaGap_ge_rem P
    unfold memPotMaint; rw [hovL, hovR]; omega
  · have hphi_le : (P.beta + P.betaScan) * (my (base + sNumG) - my (base + sNumH)) +
        (∑ u' : Fin P.nL, (my (aDegHL P base + u'.val)) ^ 2) +
        (∑ v' : Fin P.nR, (my (aDegHR P base + v'.val)) ^ 2) ≤
        (P.beta + P.betaScan) * (mx (base + sNumG) - mx (base + sNumH)) +
        (∑ u' : Fin P.nL, (mx (aDegHL P base + u'.val)) ^ 2) +
        (∑ v' : Fin P.nR, (mx (aDegHR P base + v'.val)) ^ 2) + (P.beta + P.betaScan) := by
      rw [hnumG, hnumH]
      have hsub : mx (base + sNumG) - (mx (base + sNumH) - 1) =
          (mx (base + sNumG) - mx (base + sNumH)) + 1 := by omega
      rw [hsub, Nat.mul_add, Nat.mul_one]; omega
    have hk_le := Nat.mul_le_mul_left P.kFlip hphi_le
    rw [Nat.mul_add P.kFlip _ (P.beta + P.betaScan)] at hk_le
    unfold memPotMaint; rw [hovL, hovR]; omega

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
  rcases ha with rfl | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact (hfy7 _ (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
      (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
      (Or.inl (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr))).trans
      (hf76 _ (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
        (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
        (Or.inl (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)))
  · dsimp only [aPosHR, aInM] at h1' h2'
    exact (hfy7 _ (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
      (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
      (Or.inl (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr))).trans
      (hf76 _ (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
        (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
        (Or.inl (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)))
  · dsimp only [aDegHR, aMatchR, aRightBase, aLeftBase] at h1' h2'
    exact (hfy7 _ (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
      (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
      (Or.inl (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr))).trans
      (hf76 _ (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
        (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
        (Or.inr (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)))
  · dsimp only [aAdjHR, aHK, aAdjHL, aRightBase, aLeftBase] at h1' h2'
    exact (hfy7 _ (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
      (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
      (Or.inr (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr))).trans
      (hf76 _ (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
        (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)
        (Or.inr (by cases isOv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> edcs_addr)))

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
    (∀ a, (base + sScRLen = a ∨ (aScStackR P base ≤ a ∧ a < aAdjHL P base)) → my a = mx a) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rcases ha with rfl | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          (hf65 _ (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
            (by edcs_addr))))
    · dsimp only [aPosHL, aPosHR] at h1' h2'
      exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          (hf65 _ (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
            (by edcs_addr))))
    · dsimp only [aDegHL, aMatchL, aLeftBase] at h1' h2'
      exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          (hf65 _ (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
            (by edcs_addr))))
    · dsimp only [aAdjHL, aAdjHR, aRightBase, aLeftBase] at h1' h2'
      exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans
          (hf65 _ (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr)) (Or.inl
            (by edcs_addr))))
  · exact right_region_frame_of_stacks true hu_lt hv_lt hfy7 hf76 a ha
  · rcases ha with rfl | ⟨h1', h2'⟩
    · exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          (hfm_ov6 _ (Or.inr (Or.inr (Or.inl rfl)))))
    · have h2'' : a < aRightBase P base := h2'
      dsimp only [aScStackL, aRightBase, aLeftBase] at h1' h2'
      exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans
          (hfm_ov6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, h2''⟩)))))))
  · rcases ha with rfl | ⟨h1', h2'⟩
    · exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          (hfm_ov6 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · have h2'' : a < aAdjHL P base := h2'
      dsimp only [aScStackR, aAdjHL, aRightBase, aLeftBase] at h1' h2'
      exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans
          (hfm_ov6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, h2''⟩)))))))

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
      (aOvStackR P base ≤ a ∧ a < aScStackR P base)) → my a = mx a) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rcases ha with rfl | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          (hf65 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl
            (by edcs_addr)) (Or.inl (by edcs_addr))))
    · dsimp only [aPosHL, aPosHR] at h1' h2'
      exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          (hf65 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl
            (by edcs_addr)) (Or.inl (by edcs_addr))))
    · dsimp only [aDegHL, aMatchL, aLeftBase] at h1' h2'
      exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          (hf65 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl
            (by edcs_addr)) (Or.inl (by edcs_addr))))
    · dsimp only [aAdjHL, aAdjHR, aRightBase, aLeftBase] at h1' h2'
      exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans
          (hf65 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl
            (by edcs_addr)) (Or.inr (by edcs_addr))))
  · exact right_region_frame_of_stacks false hu_lt hv_lt hfy7 hf76 a ha
  · rcases ha with rfl | rfl | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          ((hf65 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl
            (by edcs_addr)) (Or.inl (by edcs_addr))).trans
            (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl
              (by edcs_addr)) (Or.inl (by edcs_addr)) (by edcs_addr) (by edcs_addr))))
    · exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          ((hf65 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl
            (by edcs_addr)) (Or.inl (by edcs_addr))).trans
            (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl
              (by edcs_addr)) (Or.inl (by edcs_addr)) (by edcs_addr) (by edcs_addr))))
    · dsimp only [aOvStackL, aScStackL, aLeftBase] at h1' h2'
      exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          ((hf65 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl
            (by edcs_addr)) (Or.inl (by edcs_addr))).trans
            (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl
              (by edcs_addr)) (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr))))
    · dsimp only [aOvStackR, aScStackR, aRightBase, aLeftBase] at h1' h2'
      exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans
          ((hf65 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl
            (by edcs_addr)) (Or.inr (by edcs_addr))).trans
            (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl
              (by edcs_addr)) (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr))))

private theorem edcs_adjL_disj (P : Params) (base : ℕ) :
    (∀ s, s ∈ ({pDegHL, pPosHL, pAdjHL, pActL, pActLPos, pScanDegL, sActLCnt} : Finset ℕ) →
      (∀ u' < P.nL, base + s ≠ aDegHL P base + u' ∧ base + s ≠ aActL P base + u' ∧
        base + s ≠ aActLPos P base + u' ∧ base + s ≠ aScanDegL P base + u') ∧
      (∀ k < P.maxEdges, base + s ≠ aPosHL P base + k) ∧
      (∀ t < P.nL * P.betaScan, base + s ≠ aAdjHL P base + t)) ∧
    (∀ s, s ∈ ({pDegHL, pPosHL, pAdjHL, pActL, pActLPos, pScanDegL} : Finset ℕ) →
      base + sActLCnt ≠ base + s) ∧
    ((∀ u' < P.nL, ∀ k < P.maxEdges, aDegHL P base + u' ≠ aPosHL P base + k ∧
        aActL P base + u' ≠ aPosHL P base + k ∧ aActLPos P base + u' ≠ aPosHL P base + k ∧
        aScanDegL P base + u' ≠ aPosHL P base + k) ∧
      (∀ u' < P.nL, ∀ t < P.nL * P.betaScan, aDegHL P base + u' ≠ aAdjHL P base + t ∧
        aActL P base + u' ≠ aAdjHL P base + t ∧ aActLPos P base + u' ≠ aAdjHL P base + t ∧
        aScanDegL P base + u' ≠ aAdjHL P base + t) ∧
      (∀ k < P.maxEdges, ∀ t < P.nL * P.betaScan, aPosHL P base + k ≠ aAdjHL P base + t) ∧
      (∀ u1 < P.nL, ∀ u2 < P.nL, aDegHL P base + u1 ≠ aActL P base + u2 ∧
        aDegHL P base + u1 ≠ aActLPos P base + u2 ∧ aDegHL P base + u1 ≠ aScanDegL P base + u2 ∧
        aActL P base + u1 ≠ aActLPos P base + u2 ∧ aActL P base + u1 ≠ aScanDegL P base + u2 ∧
        aActLPos P base + u1 ≠ aScanDegL P base + u2)) := by
  refine ⟨fun s hs' => ?_, fun s hs' => ?_,
    fun u' hu' k hk => ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩,
    fun u' hu' t ht => ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩,
    fun k hk t ht => by edcs_addr,
    fun u1 hu1 u2 hu2 =>
      ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    exact ⟨fun u' hu' => ⟨by rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr,
      by rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr,
      by rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr,
      by rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr⟩,
      fun k hk => by rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr,
      fun t ht => by rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr

private theorem edcs_adjR_disj (P : Params) (base : ℕ) :
    (∀ s, s ∈ ({pDegHR, pPosHR, pAdjHR, pActR, pActRPos, pScanDegR, sActRCnt} : Finset ℕ) →
      (∀ v' < P.nR, base + s ≠ aDegHR P base + v' ∧ base + s ≠ aActR P base + v' ∧
        base + s ≠ aActRPos P base + v' ∧ base + s ≠ aScanDegR P base + v') ∧
      (∀ k < P.maxEdges, base + s ≠ aPosHR P base + k) ∧
      (∀ t < P.nR * P.betaScan, base + s ≠ aAdjHR P base + t)) ∧
    (∀ s, s ∈ ({pDegHR, pPosHR, pAdjHR, pActR, pActRPos, pScanDegR} : Finset ℕ) →
      base + sActRCnt ≠ base + s) ∧
    ((∀ v' < P.nR, ∀ k < P.maxEdges, aDegHR P base + v' ≠ aPosHR P base + k ∧
        aActR P base + v' ≠ aPosHR P base + k ∧ aActRPos P base + v' ≠ aPosHR P base + k ∧
        aScanDegR P base + v' ≠ aPosHR P base + k) ∧
      (∀ v' < P.nR, ∀ t < P.nR * P.betaScan, aDegHR P base + v' ≠ aAdjHR P base + t ∧
        aActR P base + v' ≠ aAdjHR P base + t ∧ aActRPos P base + v' ≠ aAdjHR P base + t ∧
        aScanDegR P base + v' ≠ aAdjHR P base + t) ∧
      (∀ k < P.maxEdges, ∀ t < P.nR * P.betaScan, aPosHR P base + k ≠ aAdjHR P base + t) ∧
      (∀ v1 < P.nR, ∀ v2 < P.nR, aDegHR P base + v1 ≠ aActR P base + v2 ∧
        aDegHR P base + v1 ≠ aActRPos P base + v2 ∧ aDegHR P base + v1 ≠ aScanDegR P base + v2 ∧
        aActR P base + v1 ≠ aActRPos P base + v2 ∧ aActR P base + v1 ≠ aScanDegR P base + v2 ∧
        aActRPos P base + v1 ≠ aScanDegR P base + v2)) := by
  refine ⟨fun s hs' => ?_, fun s hs' => ?_,
    fun v' hv' k hk => ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩,
    fun v' hv' t ht => ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩,
    fun k hk t ht => by edcs_addr,
    fun v1 hv1 v2 hv2 =>
      ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    exact ⟨fun v' hv' => ⟨by rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr,
      by rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr,
      by rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr,
      by rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr⟩,
      fun k hk => by rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr,
      fun t ht => by rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl <;> edcs_addr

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
  (fun k =>
    by rw [hinH_y k.val k.isLt]; by_cases hkh : k.val = h <;> simp [hkh, hval_bool, hs.inH_bool k])
  (fun k hk => by
    rw [hinH_y k.val k.isLt] at hk; rw [hmfy _ (by unfold MaintMod; have := k.isLt; edcs_addr)]
    by_cases hkh : k.val = h
    · rw [hkh]; simp only [hkh, Function.update_self] at hk; exact hval_alive hk
    · simp only [Function.update_of_ne hkh] at hk; exact hs.inH_alive k hk)
  hnumH_card
  (hadjL5.of_eq (fun t ht => hL_y5 _ (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by edcs_addr⟩))))
    (fun k hk => hL_y5 _ (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))
    (fun u' hu' => hL_y5 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
    (fun u' hu' => hL_y5 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
    (fun k hk => hmfy _ (by unfold MaintMod; edcs_addr)) hinH_y)
  (hadjR6.of_eq (fun t ht => hR_y6 _ (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by edcs_addr⟩))))
    (fun k hk => hR_y6 _ (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))
    (fun v' hv' => hR_y6 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
    (fun v' hv' => hR_y6 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
    (fun k hk => hmfy _ (by unfold MaintMod; edcs_addr)) hinH_y)
  (hactL5.of_eq (hL_y5 _ (Or.inl rfl))
    (fun i hi => hL_y5 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
    (fun u' hu' => hL_y5 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
    (fun u' hu' => hL_y5 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))))
  (hactR6.of_eq (hR_y6 _ (Or.inl rfl))
    (fun i hi => hR_y6 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
    (fun v' hv' => hR_y6 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
    (fun v' hv' => hR_y6 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))))
  hoL hoR hsL hsR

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
        x4.mem a = if a = aInH P base + h then (if isAdd then 1 else 0) else x.mem a) := by
  have hfit := edcs_fit_all hw
  have hpinH : x.mem (base + pInH) = aInH P base := hhdr.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x1, e1, b1, rr1, minH1, fm1⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := pInH) (idxVal := h) (val := if isAdd then 1 else 0) (idx := rH)
    (src := if isAdd then rOne else rZero) (by decide) (by cases isAdd <;> decide)
    hb hh_reg (by cases isAdd <;> simpa) (hfit.1 pInH (by decide))
    (by rw [hpinH]; exact hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by omega))
  rw [hpinH] at minH1 fm1
  have hmf1 : MaintFrame P base x.mem x1.mem := fun a ha =>
    fm1 a (fun heq => ha (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sNumH) (dst := rVal) (by decide) b1 (hfit.1 sNumH (by decide))
  rw [fm1 _ (by edcs_addr)] at rv2
  have h1_2 : x2.regs rOne = 1 :=
    (rr2 rOne (by decide) (by decide)).trans ((rr1 rOne (by decide)).trans h1)
  let newNum := if isAdd then x.mem (base + sNumH) + 1 else x.mem (base + sNumH) - 1
  have e3 : ExecWithin w
      (if isAdd then ram[ rVal ← rVal + rOne ] else ram[ rVal ← rVal - rOne ]) x2
      (x2.set rVal newNum) 1 := by
    cases isAdd <;> simp only [newNum, Bool.false_eq_true, ↓reduceIte] at hnumH_fit ⊢
    · refine WP.execWithin ?_; wram_exec [rv2, h1_2, hnumH_fit]; rfl
    · refine WP.execWithin ?_; wram_exec [rv2, h1_2, hnumH_fit]; rfl
  obtain ⟨x4, e4, rr4, mnum4, fm4⟩ := exec_storeHdr_step (w := w) (base := base)
    (slot := sNumH) (val := newNum) (src := rVal)
    (x := x2.set rVal newNum) (by decide) (by wram_simp [b2])
    (by wram_simp) (hfit.1 sNumH (by decide))
  have b4 : x4.regs rBase = base := (rr4 rBase (by decide)).trans (by wram_simp [b2])
  have hmf4 : MaintFrame P base x.mem x4.mem := hmf1.trans (fun a ha =>
    (fm4 a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))).trans (congrFun m2 a))
  have hrr4 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → x4.regs i = x.regs i := fun i h1' h2' => by
    rw [rr4 i h1']; simp only [Data.set, Function.update_of_ne h2']
    exact (rr2 i h1' h2').trans (rr1 i h1')
  have hfm14 : ∀ a, a ≠ aInH P base + h → a ≠ base + sNumH → x4.mem a = x.mem a :=
    fun a ha1 ha2 => (fm4 a ha2).trans ((congrFun m2 a).trans (fm1 a ha1))
  have hfm4_ite : ∀ a, a ≠ base + sNumH →
      x4.mem a = if a = aInH P base + h then (if isAdd then 1 else 0) else x.mem a := by
    intro a ha
    rw [fm4 a ha]; dsimp only [Data.set_mem]; rw [congrFun m2 a]
    by_cases h' : a = aInH P base + h
    · subst h'; simp [minH1]
    · simp [h', fm1 a h']
  exact ⟨x4, fun htail => (e1.seq (e2.seq (e3.seq (e4.seq htail)))).mono (by omega),
    b4, hmf4, hmf4.hdr hhdr, hrr4, by simpa using hfm4_ite (aInH P base + h) (by edcs_addr),
    mnum4, hfm14, hfm4_ite⟩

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
  have hfit := edcs_fit_all hw
  have hu_lt : u < P.nL := hu_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).1
  have hv_lt : v < P.nR := hv_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).2
  have hnumH_lt : x.mem (base + sNumH) < x.mem (base + sNumG) := by
    rw [hs.numH_eq, hp.numG_eq]
    refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hs.inH_alive k hk
    · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨h, hh_lt⟩, hal⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
  have hnumH_le_m : x.mem (base + sNumH) < P.maxEdges :=
    lt_of_lt_of_le hnumH_lt (by rw [hp.numG_eq]; exact (Finset.card_le_univ _).trans_eq (by simp))
  -- Steps 1-2: storeArr pInH rH rOne; sNumH ← sNumH + 1
  obtain ⟨x4, he14, b4, hmf4, hhdr4, hrr4, minH4, mnum4, hfm14, _⟩ :=
    exec_updateInH_numH_step true hw hb h0 h1 hh_reg hhdr hh_lt
      (by simp only [↓reduceIte]
          exact hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by omega))
  -- Step 3: adjHAddSideCode Left
  have hadjL4 : AdjSideInv P.nL P.maxEdges P.betaScan (fun t => x4.mem (aAdjHL P base + t))
      (fun k => x4.mem (aPosHL P base + k)) (fun u' => x4.mem (aDegHL P base + u'))
      (fun u' => x4.mem (aScanDegL P base + u')) (fun k => x.mem (aUEnd P base + k))
      (fun k => x.mem (aInH P base + k)) := by
    have hL := hs.adjLeft hp
    convert hL using 1 <;> funext t <;> exact hfm14 _ (by edcs_addr) (by edcs_addr)
  have hactL4 : ActInv P.nL (x4.mem (base + sActLCnt)) (fun i => x4.mem (aActL P base + i))
      (fun u' => x4.mem (aActLPos P base + u')) (fun u' => x4.mem (aDegHL P base + u')) := by
    have hA := hs.actLeft
    rw [hfm14 _ (by edcs_addr) (by edcs_addr)]
    convert hA using 1 <;> funext t <;> exact hfm14 _ (by edcs_addr) (by edcs_addr)
  obtain ⟨x5, e5, b5, rr5, hadjL5, hactL5, hdu5, hscu5, hdL_oth5, fm5⟩ :=
    exec_adjHAddSideCode (w := w) (base := base) (degPtr := pDegHL) (posPtr := pPosHL)
      (adjPtr := pAdjHL) (actPtr := pActL) (actPosPtr := pActLPos) (actCntSlot := sActLCnt)
      (scanPtr := pScanDegL) (cap := P.nL) (maxE := P.maxEdges) (betaScan := P.betaScan)
      (v := u) (h := h) (dB := aDegHL P base) (pB := aPosHL P base) (adjB := aAdjHL P base)
      (aB := aActL P base) (apB := aActLPos P base) (scB := aScanDegL P base) (vReg := rU)
      (by decide) b4 ((hrr4 rOne (by decide) (by decide)).trans h1)
      ((hrr4 rU (by decide) (by decide)).trans hu_reg)
      ((hrr4 rH (by decide) (by decide)).trans hh_reg)
      ((hrr4 rBetaScan (by decide) (by decide)).trans hbs_reg)
      hu_lt hh_lt (by rw [hfm14 _ (by edcs_addr) (by edcs_addr)]; exact hdu_lt) hu_eq hin0
      ⟨hhdr4.ptr_eq (by decide) (by decide) rfl, hhdr4.ptr_eq (by decide) (by decide) rfl,
       hhdr4.ptr_eq (by decide) (by decide) rfl, hhdr4.ptr_eq (by decide) (by decide) rfl,
       hhdr4.ptr_eq (by decide) (by decide) rfl, hhdr4.ptr_eq (by decide) (by decide) rfl⟩
      (edcs_adjL_disj P base).1 (edcs_adjL_disj P base).2.1 (edcs_adjL_disj P base).2.2
      hadjL4 hactL4
      (fun s hs' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
        rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hfit.1 _ (by decide))
      ⟨hfit.2.1, hfit.2.2.1, hfit.2.2.2.1, hfit.2.2.2.2.1, hfit.2.2.2.2.2.1,
       hfit.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hslotL_lt : u * P.betaScan + x4.mem (aDegHL P base + u) < P.nL * P.betaScan := by
    have h1' : (u + 1) * P.betaScan ≤ P.nL * P.betaScan := Nat.mul_le_mul_right _ hu_lt
    have h2' : (u + 1) * P.betaScan = u * P.betaScan + P.betaScan := Nat.add_one_mul _ _
    have h3' : x4.mem (aDegHL P base + u) < P.betaScan := by
      rw [hfm14 _ (by edcs_addr) (by edcs_addr)]; exact hdu_lt
    omega
  set dL4 := x4.mem (aDegHL P base + u) with hdL4_def
  have hmf5 : MaintFrame P base x.mem x5.mem := hmf4.trans (fun a ha =>
    fm5 a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by
        edcs_addr⟩)))))))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))))
      (by intro i hi; rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by
        edcs_addr⟩)))))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))))
  have hhdr5 : HdrInv P base x5.mem := hmf5.hdr hhdr
  have hfm_to5 : ∀ a, a ≠ base + sActLCnt → a ≠ aPosHL P base + h →
      a ≠ aAdjHL P base + (u * P.betaScan + dL4) →
      a ≠ aDegHL P base + u → a ≠ aScanDegL P base + u →
      (∀ i < P.nL, a ≠ aActL P base + i) → a ≠ aActLPos P base + u →
      a ≠ aInH P base + h → a ≠ base + sNumH → x5.mem a = x.mem a :=
    fun a h1' h2' h3' h4' h5' h6' h7' h8' h9' =>
      (fm5 a h1' h2' h3' h4' h5' h6' h7').trans (hfm14 a h8' h9')
  -- Step 4: adjHAddSideCode Right
  have hadjR5 := (hs.adjRight hp).of_eq
    (fun t ht =>
      hfm_to5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (fun i hi => by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun k hk =>
      hfm_to5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (fun i hi => by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun v' hv' =>
      hfm_to5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (fun i hi => by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun v' hv' =>
      hfm_to5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (fun i hi => by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hactR5 := hs.actRight.of_eq
    (hfm_to5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (fun i hi => by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun i hi =>
      hfm_to5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (fun i hi => by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun v' hv' =>
      hfm_to5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (fun i hi => by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun v' hv' =>
      hfm_to5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (fun i hi => by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
  have hdv5_eq : x5.mem (aDegHR P base + v) = x.mem (aDegHR P base + v) :=
    hfm_to5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (fun i hi => by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
  have hrr5 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 →
      x5.regs i = x.regs i := fun i h1' h2' h3' h4' =>
    (rr5 i h1' h2' h3' h4').trans (hrr4 i h1' h2')
  obtain ⟨x6, e6, b6, rr6, hadjR6, hactR6, hdv6, hscv6, hdR_oth6, fm6⟩ :=
    exec_adjHAddSideCode (w := w) (base := base) (degPtr := pDegHR) (posPtr := pPosHR)
      (adjPtr := pAdjHR) (actPtr := pActR) (actPosPtr := pActRPos) (actCntSlot := sActRCnt)
      (scanPtr := pScanDegR) (cap := P.nR) (maxE := P.maxEdges) (betaScan := P.betaScan)
      (v := v) (h := h) (dB := aDegHR P base) (pB := aPosHR P base) (adjB := aAdjHR P base)
      (aB := aActR P base) (apB := aActRPos P base) (scB := aScanDegR P base) (vReg := rV)
      (by decide) b5 ((hrr5 rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
      ((hrr5 rV (by decide) (by decide) (by decide) (by decide)).trans hv_reg)
      ((hrr5 rH (by decide) (by decide) (by decide) (by decide)).trans hh_reg)
      ((hrr5 rBetaScan (by decide) (by decide) (by decide) (by decide)).trans hbs_reg)
      hv_lt hh_lt (by rw [hdv5_eq]; exact hdv_lt) hv_eq hin0
      ⟨hhdr5.ptr_eq (by decide) (by decide) rfl, hhdr5.ptr_eq (by decide) (by decide) rfl,
       hhdr5.ptr_eq (by decide) (by decide) rfl, hhdr5.ptr_eq (by decide) (by decide) rfl,
       hhdr5.ptr_eq (by decide) (by decide) rfl, hhdr5.ptr_eq (by decide) (by decide) rfl⟩
      (edcs_adjR_disj P base).1 (edcs_adjR_disj P base).2.1 (edcs_adjR_disj P base).2.2
      hadjR5 hactR5
      (fun s hs' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
        rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hfit.1 _ (by decide))
      ⟨hfit.2.2.2.2.2.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hslotR_lt : v * P.betaScan + x5.mem (aDegHR P base + v) < P.nR * P.betaScan := by
    have h1' : (v + 1) * P.betaScan ≤ P.nR * P.betaScan := Nat.mul_le_mul_right _ hv_lt
    have h2' : (v + 1) * P.betaScan = v * P.betaScan + P.betaScan := Nat.add_one_mul _ _
    omega
  set dR5 := x5.mem (aDegHR P base + v) with hdR5_def
  have hmf6 : MaintFrame P base x.mem x6.mem := hmf5.trans (fun a ha =>
    fm6 a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by
        edcs_addr⟩)))))))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by
        edcs_addr⟩)))))))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by
        edcs_addr⟩)))))))
      (by intro i hi; rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by
        edcs_addr, by edcs_addr⟩)))))))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by
        edcs_addr⟩))))))))
  have hhdr6 : HdrInv P base x6.mem := hmf6.hdr hhdr
  have hrr6 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 →
      x6.regs i = x.regs i := fun i h1' h2' h3' h4' =>
    (rr6 i h1' h2' h3' h4').trans (hrr5 i h1' h2' h3' h4')
  have hf65 : ∀ a, a ≠ base + sActRCnt → (a < aPosHR P base ∨ aPosHR P base + P.maxEdges ≤ a) →
      (a < aDegHR P base ∨ aMatchR P base ≤ a) →
      (a < aAdjHR P base ∨ aHK P base ≤ a) → x6.mem a = x5.mem a :=
    fun a h1' h2' h3' h4' => fm6 a h1'
      (ne_of_out h2' (by edcs_addr) (by edcs_addr))
      (ne_of_out h4' (by edcs_addr) (by edcs_addr))
      (ne_of_out h3' (by edcs_addr) (by edcs_addr))
      (ne_of_out h3' (by edcs_addr) (by edcs_addr))
      (fun i hi => ne_of_out h3' (by edcs_addr) (by edcs_addr))
      (ne_of_out h3' (by edcs_addr) (by edcs_addr))
  have hfm_ov6 : ∀ a, (base + sOvLLen = a ∨ base + sOvRLen = a ∨ base + sScLLen = a ∨
      base + sScRLen = a ∨ (aOvStackL P base ≤ a ∧ a < aRightBase P base) ∨
      (aOvStackR P base ≤ a ∧ a < aAdjHL P base)) → x6.mem a = x.mem a := by
    intro a ha
    have h65 : x6.mem a = x5.mem a := by
      rcases ha with rfl | rfl | rfl | rfl | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hf65 _ (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
          (by edcs_addr))
      · exact hf65 _ (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
          (by edcs_addr))
      · exact hf65 _ (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
          (by edcs_addr))
      · exact hf65 _ (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
          (by edcs_addr))
      · exact hf65 _ (by dsimp only [aOvStackL, aRightBase, aLeftBase] at h1' h2'; edcs_addr)
          (Or.inr (by dsimp only [aOvStackL, aRightBase, aLeftBase] at h1' h2'; edcs_addr))
          (Or.inl (by dsimp only [aOvStackL, aRightBase, aLeftBase] at h1' h2'; edcs_addr))
          (Or.inl (by dsimp only [aOvStackL, aRightBase, aLeftBase] at h1' h2'; edcs_addr))
      · exact hf65 _
          (by dsimp only [aOvStackR, aAdjHL, aRightBase, aLeftBase] at h1' h2'; edcs_addr)
          (Or.inr (by dsimp only [aOvStackR, aAdjHL, aRightBase, aLeftBase] at h1' h2'; edcs_addr))
          (Or.inr (by dsimp only [aOvStackR, aAdjHL, aRightBase, aLeftBase] at h1' h2'; edcs_addr))
          (Or.inl (by dsimp only [aOvStackR, aAdjHL, aRightBase, aLeftBase] at h1' h2'; edcs_addr))
    rw [h65]
    rcases ha with rfl | rfl | rfl | rfl | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact hfm_to5 _
        (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (fun i hi =>
          by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
    · exact hfm_to5 _
        (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (fun i hi =>
          by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
    · exact hfm_to5 _
        (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (fun i hi =>
          by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
    · exact hfm_to5 _
        (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (fun i hi =>
          by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
    · dsimp only [aOvStackL, aRightBase, aLeftBase] at h1' h2'
      exact hfm_to5 _
        (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (fun i hi =>
          by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
    · dsimp only [aOvStackR, aAdjHL, aRightBase, aLeftBase] at h1' h2'
      exact hfm_to5 _
        (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (fun i hi =>
          by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
  -- Step 5: pushStackCode Left (ovStackL)
  have hovL6 := hs.ovLStack.of_eq (hfm_ov6 _ (Or.inl rfl))
    (fun i hi =>
      hfm_ov6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))))
    (fun u' hu' =>
      hfm_ov6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))))
  obtain ⟨x7, e7, b7, rr7, hovL7, hinOvL_u7, hovLLen7, fm7⟩ := exec_pushStackCode (w := w)
    (base := base) (flagPtrSlot := pInOvL) (stackPtrSlot := pOvStackL) (lenSlot := sOvLLen)
    (cap := P.nL) (v := u) (sBase := aOvStackL P base) (fBase := aInOvL P base) (vReg := rU)
    (by decide) b6 ((hrr6 rZero (by decide) (by decide) (by decide) (by decide)).trans h0)
    ((hrr6 rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((hrr6 rU (by decide) (by decide) (by decide) (by decide)).trans hu_reg) hu_lt
    (hhdr6.ptr_eq (by decide) (by decide) rfl) (hhdr6.ptr_eq (by decide) (by decide) rfl)
    (fun a b ha hb => by edcs_addr) (fun a ha => ⟨by edcs_addr, by edcs_addr⟩)
    (fun a ha =>
      ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩)
    hovL6 ⟨hfit.1 _ (by decide), hfit.1 _ (by decide), hfit.1 _ (by decide)⟩
    ⟨hfit.2.2.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.1⟩
  have hmf7 : MaintFrame P base x.mem x7.mem := hmf6.trans (fun a ha =>
    fm7 a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by
        edcs_addr⟩))))))
      (by intro i hi; rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by
        edcs_addr⟩)))))))
  have hhdr7 : HdrInv P base x7.mem := hmf7.hdr hhdr
  have hrr7 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 →
      x7.regs i = x.regs i := fun i h1' h2' h3' h4' =>
    (rr7 i h1' h2').trans (hrr6 i h1' h2' h3' h4')
  have hf76 : ∀ a, a ≠ base + sOvLLen → a ≠ aInOvL P base + u →
      (a < aOvStackL P base ∨ aInOvL P base ≤ a) → x7.mem a = x6.mem a :=
    fun a h1' h2' h3' => fm7 a h1' h2' (fun i hi => ne_of_out h3' (by edcs_addr) (by edcs_addr))
  -- Step 6: pushStackCode Right (ovStackR)
  have hfm_ovR7 : ∀ a, (base + sOvRLen = a ∨
      (aOvStackR P base ≤ a ∧ a < aScStackR P base)) → x7.mem a = x.mem a := fun a ha => by
    rcases ha with rfl | ⟨h1', h2'⟩
    · exact (hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        (hfm_ov6 _ (Or.inr (Or.inl rfl)))
    · have h1'' : aOvStackR P base ≤ a := h1'; have h2'' : a < aScStackR P base := h2'
      dsimp only [aOvStackR, aScStackR, aRightBase, aLeftBase] at h1' h2'
      exact (hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans
        (hfm_ov6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1'', by edcs_addr⟩))))))
  have hovR7 := hs.ovRStack.of_eq (hfm_ovR7 _ (Or.inl rfl))
    (fun i hi => hfm_ovR7 _ (Or.inr ⟨by edcs_addr, by edcs_addr⟩))
    (fun v' hv' => hfm_ovR7 _ (Or.inr ⟨by edcs_addr, by edcs_addr⟩))
  obtain ⟨y, e8, by_, rry, hovRy, hinOvR_vy, hovRLeny, fmy⟩ := exec_pushStackCode (w := w)
    (base := base) (flagPtrSlot := pInOvR) (stackPtrSlot := pOvStackR) (lenSlot := sOvRLen)
    (cap := P.nR) (v := v) (sBase := aOvStackR P base) (fBase := aInOvR P base) (vReg := rV)
    (by decide) b7 ((hrr7 rZero (by decide) (by decide) (by decide) (by decide)).trans h0)
    ((hrr7 rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((hrr7 rV (by decide) (by decide) (by decide) (by decide)).trans hv_reg) hv_lt
    (hhdr7.ptr_eq (by decide) (by decide) rfl) (hhdr7.ptr_eq (by decide) (by decide) rfl)
    (fun a b ha hb => by edcs_addr) (fun a ha => ⟨by edcs_addr, by edcs_addr⟩)
    (fun a ha =>
      ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩)
    hovR7 ⟨hfit.1 _ (by decide), hfit.1 _ (by decide), hfit.1 _ (by decide)⟩
    ⟨hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have he_exec : ExecWithin w addToHCode x y 200 :=
    (he14 (e5.seq (e6.seq (e7.seq e8)))).mono (by omega)
  clear he14 e5 e6 e7 e8
  have hmfy : MaintFrame P base x.mem y.mem := hmf7.trans (fun a ha =>
    fmy a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by
        edcs_addr⟩)))))))
      (by intro i hi; rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by
        edcs_addr, by edcs_addr⟩))))))))
  have hfy7 : ∀ a, a ≠ base + sOvRLen → a ≠ aInOvR P base + v →
      (a < aOvStackR P base ∨ aInOvR P base ≤ a) → y.mem a = x7.mem a :=
    fun a h1' h2' h3' => fmy a h1' h2' (fun i hi => ne_of_out h3' (by edcs_addr) (by edcs_addr))
  have hinH_y : ∀ k < P.maxEdges, y.mem (aInH P base + k) =
      Function.update (fun k => x.mem (aInH P base + k)) h 1 k := by
    intro k hk
    have h1' : y.mem (aInH P base + k) = x4.mem (aInH P base + k) :=
      (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          ((hf65 _ (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))
            (Or.inl (by edcs_addr))).trans
            (fm5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
              (fun i hi => by edcs_addr) (by edcs_addr))))
    rw [h1']
    by_cases hkh : k = h
    · subst hkh
      simp only [Function.update_self]
      exact minH4
    · simp only [Function.update_of_ne hkh]; exact hfm14 _ (by omega) (by edcs_addr)
  have hnumH_y : y.mem (base + sNumH) = x.mem (base + sNumH) + 1 :=
    (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
      ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf65 _ (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))
          (Or.inl (by edcs_addr))).trans
          ((fm5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
            (fun i hi => by edcs_addr) (by edcs_addr)).trans mnum4)))
  have hnumH_card : y.mem (base + sNumH) =
      (Finset.univ.filter fun k : Fin P.maxEdges => y.mem (aInH P base + k.val) = 1).card := by
    rw [hnumH_y, hs.numH_eq]
    have hset : (Finset.univ.filter fun k : Fin P.maxEdges => y.mem (aInH P base + k.val) = 1) =
        insert ⟨h, hh_lt⟩ (Finset.univ.filter fun k : Fin P.maxEdges =>
          x.mem (aInH P base + k.val) = 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, hinH_y k.val k.isLt]
      by_cases hkh : k.val = h <;> simp [hkh]
    rw [hset, Finset.card_insert_of_notMem (by simp [hin0])]
  obtain ⟨hL_y5, hR_y6, hscL_eq, hscR_eq⟩ := addToH_region_frame hu_lt hv_lt hfy7 hf76 hf65 hfm_ov6
  have hsub_y : SubgraphInv P base y.mem := edcs_sub_from_steps hs hh_lt hinH_y (Or.inr rfl)
    (fun _ => hal) hnumH_card hmfy hL_y5 hR_y6 hadjL5 hadjR6 hactL5 hactR6
    (hovL7.of_eq (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)))
      (fun i hi => hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)))
      (fun u' hu' => hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))))
    hovRy
    (hs.scLStack.of_eq (hscL_eq _ (Or.inl rfl))
      (fun i hi => hscL_eq _ (Or.inr ⟨by edcs_addr, by edcs_addr⟩))
      (fun u' hu' => hscL_eq _ (Or.inr ⟨by edcs_addr, by edcs_addr⟩)))
    (hs.scRStack.of_eq (hscR_eq _ (Or.inl rfl))
      (fun i hi => hscR_eq _ (Or.inr ⟨by edcs_addr, by edcs_addr⟩))
      (fun v' hv' => hscR_eq _ (Or.inr ⟨by edcs_addr, by edcs_addr⟩)))
  -- Degree, scanDeg, and stack summaries
  have hdu_y : y.mem (aDegHL P base + u) = x.mem (aDegHL P base + u) + 1 := by
    rw [hL_y5 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))), hdu5, hdL4_def,
      hfm14 _ (by edcs_addr) (by edcs_addr)]
  have hdv_y : y.mem (aDegHR P base + v) = x.mem (aDegHR P base + v) + 1 := by
    rw [hR_y6 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))), hdv6, hdv5_eq]
  have hdL_oth_y : ∀ u' < P.nL, u' ≠ u → y.mem (aDegHL P base + u') = x.mem (aDegHL P base + u') :=
    fun u' hu' hne => by
      rw [hL_y5 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))),
        (hdL_oth5 u' hu' hne).1, hfm14 _ (by edcs_addr) (by edcs_addr)]
  have hdR_oth_y : ∀ v' < P.nR, v' ≠ v → y.mem (aDegHR P base + v') = x.mem (aDegHR P base + v') :=
    fun v' hv' hne => by
      rw [hR_y6 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))),
        (hdR_oth6 v' hv' hne).1,
        hfm_to5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (fun i hi => by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)]
  have hscL_y : ∀ u' < P.nL, x.mem (aScanDegL P base + u') ≤ y.mem (aScanDegL P base + u') ∧
      y.mem (aScanDegL P base + u') - y.mem (aDegHL P base + u') ≤
        x.mem (aScanDegL P base + u') - x.mem (aDegHL P base + u') := by
    intro u' hu'
    by_cases heq : u' = u
    · subst heq
      have hsc := hs.scanDegL_ge ⟨u', hu'⟩
      have hsc_eq : y.mem (aScanDegL P base + u') =
          max (x.mem (aScanDegL P base + u')) (x.mem (aDegHL P base + u') + 1) := by
        rw [hL_y5 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))), hscu5, hdL4_def,
          hfm14 _ (by edcs_addr) (by edcs_addr), hfm14 _ (by edcs_addr) (by edcs_addr)]
      rw [hsc_eq, hdu_y]; omega
    · have h1' : y.mem (aScanDegL P base + u') = x.mem (aScanDegL P base + u') := by
        rw [hL_y5 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))),
          (hdL_oth5 u' hu' heq).2, hfm14 _ (by edcs_addr) (by edcs_addr)]
      rw [h1', hdL_oth_y u' hu' heq]; exact ⟨le_refl _, le_refl _⟩
  have hscR_y : ∀ v' < P.nR, x.mem (aScanDegR P base + v') ≤ y.mem (aScanDegR P base + v') ∧
      y.mem (aScanDegR P base + v') - y.mem (aDegHR P base + v') ≤
        x.mem (aScanDegR P base + v') - x.mem (aDegHR P base + v') := by
    intro v' hv'
    by_cases heq : v' = v
    · subst heq
      have hsc := hs.scanDegR_ge ⟨v', hv'⟩
      have hsc_eq : y.mem (aScanDegR P base + v') =
          max (x.mem (aScanDegR P base + v')) (x.mem (aDegHR P base + v') + 1) := by
        rw [hR_y6 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))), hscv6, hdv5_eq,
          hfm_to5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
            (fun i hi => by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)]
      rw [hsc_eq, hdv_y]; omega
    · have h1' : y.mem (aScanDegR P base + v') = x.mem (aScanDegR P base + v') := by
        rw [hR_y6 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))),
          (hdR_oth6 v' hv' heq).2,
          hfm_to5 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
            (fun i hi => by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)]
      rw [h1', hdR_oth_y v' hv' heq]; exact ⟨le_refl _, le_refl _⟩
  have hinOvL_y : ∀ u' < P.nL, x.mem (aInOvL P base + u') = 1 → y.mem (aInOvL P base + u') = 1 := by
    intro u' hu' h1'
    by_cases heq : u' = u
    · subst heq
      exact (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans hinOvL_u7
    · rw [hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)),
        hf76 _ (by edcs_addr) (by omega) (Or.inr (by edcs_addr)),
        hfm_ov6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))))]
      exact h1'
  have hinOvR_y : ∀ v' < P.nR, x.mem (aInOvR P base + v') = 1 → y.mem (aInOvR P base + v') = 1 := by
    intro v' hv' h1'
    by_cases heq : v' = v
    · subst heq; exact hinOvR_vy
    · rw [hfy7 _ (by edcs_addr) (by omega) (Or.inr (by edcs_addr)),
        hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)),
        hfm_ov6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by edcs_addr⟩)))))]
      exact h1'
  have hinScL_y : ∀ u' < P.nL, y.mem (aInScL P base + u') = x.mem (aInScL P base + u') :=
    fun u' hu' => (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
      ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans
        (hfm_ov6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))))))
  have hinScR_y : ∀ v' < P.nR, y.mem (aInScR P base + v') = x.mem (aInScR P base + v') :=
    fun v' hv' => (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans
      ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans
        (hfm_ov6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by edcs_addr⟩)))))))
  refine ⟨y, he_exec, by_, fun i h1' h2' h3' h4' => (rry i h1' h2').trans (hrr7 i h1' h2' h3' h4'),
    hmfy, hsub_y, by rw [hinH_y h hh_lt]; simp, fun k hk hne => by rw [hinH_y k hk]; simp [hne],
    hdu_y, hdv_y, hdL_oth_y, hdR_oth_y, hscL_y, hscR_y,
    (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans hinOvL_u7, hinOvR_vy,
    hinOvL_y, hinOvR_y, hinScL_y, hinScR_y, ?_⟩
  -- Potential drop when degHL[u] + degHR[v] < betaScan
  intro hsum_lt
  exact potMaint_addToH hu_lt hv_lt (hmfy _ (by unfold MaintMod; edcs_addr)) hnumH_y hnumH_lt
    hdu_y hdv_y hdL_oth_y hdR_oth_y (fun u' hu' => (hscL_y u' hu').2) (fun v' hv' =>
      (hscR_y v' hv').2)
    (by rw [hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by
      edcs_addr))]; rwa [hfm_ov6 _ (Or.inl rfl)] at hovLLen7)
    (by rwa [hfm_ovR7 _ (Or.inl rfl)] at hovRLeny) (hscL_eq _ (Or.inl rfl))
      (hscR_eq _ (Or.inl rfl)) hsum_lt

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
      (x1.set rVal len') 1 := by
    refine WP.execWithin ?_
    have hf : Fits w len' := hfit_a.2.of_le (by omega)
    wram_exec [rv1, h1_1, hf]; rfl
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
    hdst.2.2.1 (by decide) b3 hrv3 hfit_s.2.1 (by rw [hps3]; exact hfit_a.2.of_le (by omega))
  rw [hps3, fm3 _ (hdisj_len len' hlen'_cap).1.symm] at rv4
  have hpf4 : x4.mem (base + flagPtr) = fB :=
    (congrFun m4 _).trans ((fm3 _ (hdisj_ptrs v hv_lt).2.2.1.symm).trans hfB)
  have h0_4 : x4.regs rZero = 0 := by
    rw [rr4 rZero (by decide) hdst.2.2.2.1.symm, rr3 rZero (by decide)]
    simp only [Data.set, Function.update_of_ne (show rZero ≠ rVal by decide)]
    exact (rr1 rZero (by decide) (by decide)).trans h0
  obtain ⟨y, e5, by_, rry, mf5, fm5⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := flagPtr) (idxVal := v) (val := 0) (idx := dst) (src := rZero)
    hdst.1 (by decide) b4 rv4 h0_4 hfit_s.1 (by rw [hpf4]; exact hfit_a.1.of_le (by omega))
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
    refine ⟨by omega, fun i hi => ?_, fun i j hi hj => ?_, fun u hu => ?_⟩
    · have hm := hs.mem_valid i (lt_trans hi hlen'_lt)
      have hne : x.mem (sB + i) ≠ v := fun heq =>
        absurd (hs.nodup i len' (lt_trans hi hlen'_lt) hlen'_lt heq) (by omega)
      rw [hs_eq i (lt_of_lt_of_le hi (by omega)), hfm _ (hdisj_len _ hm.1).2.symm (by omega)]
      exact hm
    · rw [hs_eq i (lt_of_lt_of_le hi (by omega)), hs_eq j (lt_of_lt_of_le hj (by omega))]
      exact hs.nodup i j (lt_trans hi hlen'_lt) (lt_trans hj hlen'_lt)
    · by_cases huv : u = v
      · subst huv; rw [mf5]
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
  refine ⟨y, (e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono (by omega), by_,
    fun i h1' h2' h3' => by
      rw [rry i h1', rr4 i h1' h3', rr3 i h1']
      simp only [Data.set, Function.update_of_ne h2']; exact rr1 i h1' h2',
    by rw [rry dst hdst.1]; exact rv4, by rw [rry dst hdst.1, rv4]; exact hv_lt,
    hlen_y, hst_y, by rw [rry dst hdst.1, rv4]; exact mf5,
    fun a h1' h2' => hfm a h1' (by rwa [rry dst hdst.1, rv4] at h2')⟩

private theorem edcs_scStack_disj (P : Params) (base : ℕ) :
    ((∀ a b, a < P.nL → b < P.nL → aScStackL P base + a ≠ aInScL P base + b) ∧
     (∀ a < P.nL, base + sScLLen ≠ aScStackL P base + a ∧ base + sScLLen ≠ aInScL P base + a) ∧
     (∀ a < P.nL, base + pInScL ≠ aInScL P base + a ∧ base + pScStackL ≠ aInScL P base + a ∧
       base + pInScL ≠ aScStackL P base + a ∧ base + pScStackL ≠ aScStackL P base + a ∧
       base + sScLLen ≠ base + pInScL ∧ base + sScLLen ≠ base + pScStackL)) ∧
    ((∀ a b, a < P.nR → b < P.nR → aScStackR P base + a ≠ aInScR P base + b) ∧
     (∀ a < P.nR, base + sScRLen ≠ aScStackR P base + a ∧ base + sScRLen ≠ aInScR P base + a) ∧
     (∀ a < P.nR, base + pInScR ≠ aInScR P base + a ∧ base + pScStackR ≠ aInScR P base + a ∧
       base + pInScR ≠ aScStackR P base + a ∧ base + pScStackR ≠ aScStackR P base + a ∧
       base + sScRLen ≠ base + pInScR ∧ base + sScRLen ≠ base + pScStackR)) :=
  ⟨⟨fun _ _ _ _ => by edcs_addr, fun _ _ => ⟨by edcs_addr, by edcs_addr⟩,
    fun _ _ =>
      ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩⟩,
   ⟨fun _ _ _ _ => by edcs_addr, fun _ _ => ⟨by edcs_addr, by edcs_addr⟩,
    fun _ _ =>
      ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩⟩⟩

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
    m6 (aScanDegR P base + v) = mx (aScanDegR P base + v) :=
  ⟨(hf65 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
    (by edcs_addr))).trans
    (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
      (by edcs_addr)) (by edcs_addr) (by edcs_addr)),
   (hf65 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
     (by edcs_addr))).trans
    (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
      (by edcs_addr)) (by edcs_addr) (by edcs_addr)),
   fun _ _ =>
     (hf65 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
       (by edcs_addr))).trans
    (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inr
      (by edcs_addr)) (by edcs_addr) (by edcs_addr)),
   fun _ _ =>
     (hf65 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
       (by edcs_addr))).trans
    (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inr
      (by edcs_addr)) (by edcs_addr) (by edcs_addr)),
   fun _ _ =>
     (hf65 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inr
       (by edcs_addr))).trans
    (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inr
      (by edcs_addr)) (by edcs_addr) (by edcs_addr)),
   fun _ _ =>
     (hf65 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inr
       (by edcs_addr))).trans
    (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inr
      (by edcs_addr)) (by edcs_addr) (by edcs_addr)),
   (hf65 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
     (by edcs_addr))).trans
    (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
      (by edcs_addr)) (by edcs_addr) (by edcs_addr)),
   (hf65 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inl
     (by edcs_addr))).trans
    (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)) (Or.inr
      (by edcs_addr)) (by edcs_addr) (by edcs_addr))⟩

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
  have hinH_y : ∀ k < P.maxEdges, my (aInH P base + k) =
      Function.update (fun k => mx (aInH P base + k)) h 0 k := fun k hk => by
    have h1' : my (aInH P base + k) = m4 (aInH P base + k) :=
      (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
          ((hf65 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))
            (Or.inl (by edcs_addr))).trans
            (fm5 _ (by edcs_addr) (by edcs_addr) (fun _ _ => by edcs_addr) (fun _ _ => by edcs_addr)
              (fun _ _ => by edcs_addr) (fun _ _ => by edcs_addr))))
    rw [h1', fm4 _ (by edcs_addr), m2]
    by_cases hkh : k = h <;> simp [hkh]
  have hnumH_y : my (base + sNumH) = mx (base + sNumH) - 1 :=
    (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
      ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans
        ((hf65 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))
          (Or.inl (by edcs_addr))).trans
          ((fm5 _ (by edcs_addr) (by edcs_addr) (fun _ _ => by edcs_addr) (fun _ _ => by edcs_addr)
            (fun _ _ => by edcs_addr) (fun _ _ => by edcs_addr)).trans mnum4)))
  refine ⟨hinH_y, hnumH_y, ?_⟩
  rw [hnumH_y, hs.numH_eq]
  have hset : (Finset.univ.filter fun k : Fin P.maxEdges => my (aInH P base + k.val) = 1) =
      (Finset.univ.filter fun k : Fin P.maxEdges => mx (aInH P base + k.val) = 1).erase ⟨h,
        hh_lt⟩ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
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
  have hfit := edcs_fit_all hw
  have hal := hs.inH_alive ⟨h, hh_lt⟩ hin1
  have hu_lt : u < P.nL := hu_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).1
  have hv_lt : v < P.nR := hv_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).2
  have hnumH_le_m : x.mem (base + sNumH) ≤ P.maxEdges := by
    rw [hs.numH_eq]; exact (Finset.card_le_univ _).trans_eq (by simp)
  -- Steps 1-2: inH[h] ← 0; sNumH ← sNumH - 1
  obtain ⟨x4, he14, b4, hmf4, hhdr4, hrr4, _, mnum4, hfm14, hfm4_ite⟩ :=
    exec_updateInH_numH_step false hw hb h0 h1 hh_reg hhdr hh_lt
      (by simp only [Bool.false_eq_true, ↓reduceIte]
          exact hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by omega))
  -- Step 3: adjHRemSideCode Left
  have hadjL4 := (hs.adjLeft hp).of_eq
    (fun t ht => hfm14 _ (by edcs_addr) (by edcs_addr))
    (fun k hk => hfm14 _ (by edcs_addr) (by edcs_addr))
    (fun u' hu' => hfm14 _ (by edcs_addr) (by edcs_addr))
    (fun u' hu' => hfm14 _ (by edcs_addr) (by edcs_addr)) (fun _ _ => rfl) (fun _ _ => rfl)
  have hactL4 := hs.actLeft.of_eq (hfm14 _ (by edcs_addr) (by edcs_addr))
    (fun i hi => hfm14 _ (by edcs_addr) (by edcs_addr))
    (fun u' hu' => hfm14 _ (by edcs_addr) (by edcs_addr))
    (fun u' hu' => hfm14 _ (by edcs_addr) (by edcs_addr))
  obtain ⟨x5, e5, b5, rr5, hadjL5, hactL5, hdu_pos5, hdu5, hdL_oth5, hadjL_pre5, fm5⟩ :=
    exec_adjHRemSideCode (w := w) (base := base) (degPtr := pDegHL) (posPtr := pPosHL)
      (adjPtr := pAdjHL) (actPtr := pActL) (actPosPtr := pActLPos) (actCntSlot := sActLCnt)
      (cap := P.nL) (maxE := P.maxEdges) (betaScan := P.betaScan)
      (v := u) (h := h) (dB := aDegHL P base) (pB := aPosHL P base) (adjB := aAdjHL P base)
      (aB := aActL P base) (apB := aActLPos P base) (scB := aScanDegL P base) (vReg := rU)
      (by decide) b4 ((hrr4 rZero (by decide) (by decide)).trans h0)
      ((hrr4 rOne (by decide) (by decide)).trans h1)
      ((hrr4 rU (by decide) (by decide)).trans hu_reg)
      ((hrr4 rH (by decide) (by decide)).trans hh_reg)
      ((hrr4 rBetaScan (by decide) (by decide)).trans hbs_reg) hu_lt hh_lt hu_eq hin1
      ⟨hhdr4.ptr_eq (by decide) (by decide) rfl, hhdr4.ptr_eq (by decide) (by decide) rfl,
       hhdr4.ptr_eq (by decide) (by decide) rfl, hhdr4.ptr_eq (by decide) (by decide) rfl,
       hhdr4.ptr_eq (by decide) (by decide) rfl⟩
      (fun s hs' =>
        (edcs_adjL_disj P base).1 s
          (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs' ⊢; tauto))
      (fun s hs' =>
        (edcs_adjL_disj P base).2.1 s
          (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs' ⊢; tauto))
      (edcs_adjL_disj P base).2.2
      hadjL4 hactL4
      (fun s hs' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
        rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact hfit.1 _ (by decide))
      ⟨hfit.2.1, hfit.2.2.1, hfit.2.2.2.1, hfit.2.2.2.2.1, hfit.2.2.2.2.2.1,
       hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hmf5 : MaintFrame P base x.mem x5.mem := hmf4.trans (fun a ha =>
    fm5 a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))))
      (by intro k hk; rintro rfl; exact ha (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
      (by intro t ht; rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by
        edcs_addr, by edcs_addr⟩)))))))
      (by intro i hi; rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by
        edcs_addr⟩)))))
      (by intro u' hu'; rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by
        edcs_addr⟩))))))
  have hhdr5 : HdrInv P base x5.mem := hmf5.hdr hhdr
  have hfm_to5 : ∀ a, a ≠ base + sActLCnt → a ≠ aDegHL P base + u →
      (a < aPosHL P base ∨ aPosHR P base ≤ a) → (a < aAdjHL P base ∨ aAdjHR P base ≤ a) →
      (a < aActL P base ∨ aMatchL P base ≤ a) → a ≠ aInH P base + h → a ≠ base + sNumH →
      x5.mem a = x.mem a := fun a h1' h2' h3' h4' h5' h6' h7' =>
    (fm5 a h1' h2' (fun k hk => ne_of_out h3' (by edcs_addr) (by edcs_addr))
      (fun t ht => ne_of_out h4' (by edcs_addr) (by edcs_addr))
      (fun i hi => ne_of_out h5' (by edcs_addr) (by edcs_addr))
      (fun u' hu' => ne_of_out h5' (by edcs_addr) (by edcs_addr))).trans (hfm14 a h6' h7')
  have hrr5 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
      i ≠ rTmp1 → x5.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' =>
    (rr5 i h1' h2' h3' h4' h5' h6').trans (hrr4 i h1' h2')
  -- Step 4: adjHRemSideCode Right
  have hadjR5 := (hs.adjRight hp).of_eq
    (fun t ht => hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))
      (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr))
    (fun k hk => hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))
      (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (by edcs_addr) (by edcs_addr))
    (fun v' hv' => hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))
      (Or.inl (by edcs_addr)) (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr))
    (fun v' hv' => hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))
      (Or.inl (by edcs_addr)) (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr))
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hactR5 := hs.actRight.of_eq
    (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))
      (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (by edcs_addr) (by edcs_addr))
    (fun i hi => hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))
      (Or.inl (by edcs_addr)) (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr))
    (fun v' hv' => hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))
      (Or.inl (by edcs_addr)) (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr))
    (fun v' hv' => hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))
      (Or.inl (by edcs_addr)) (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr))
  obtain ⟨x6, e6, b6, rr6, hadjR6, hactR6, hdv_pos6, hdv6, hdR_oth6, hadjR_pre6, fm6⟩ :=
    exec_adjHRemSideCode (w := w) (base := base) (degPtr := pDegHR) (posPtr := pPosHR)
      (adjPtr := pAdjHR) (actPtr := pActR) (actPosPtr := pActRPos) (actCntSlot := sActRCnt)
      (cap := P.nR) (maxE := P.maxEdges) (betaScan := P.betaScan)
      (v := v) (h := h) (dB := aDegHR P base) (pB := aPosHR P base) (adjB := aAdjHR P base)
      (aB := aActR P base) (apB := aActRPos P base) (scB := aScanDegR P base) (vReg := rV)
      (by decide) b5 ((hrr5 rZero
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0)
      ((hrr5 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
      ((hrr5 rV
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_reg)
      ((hrr5 rH
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hh_reg)
      ((hrr5 rBetaScan
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbs_reg)
      hv_lt hh_lt hv_eq hin1
      ⟨hhdr5.ptr_eq (by decide) (by decide) rfl, hhdr5.ptr_eq (by decide) (by decide) rfl,
       hhdr5.ptr_eq (by decide) (by decide) rfl, hhdr5.ptr_eq (by decide) (by decide) rfl,
       hhdr5.ptr_eq (by decide) (by decide) rfl⟩
      (fun s hs' =>
        (edcs_adjR_disj P base).1 s
          (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs' ⊢; tauto))
      (fun s hs' =>
        (edcs_adjR_disj P base).2.1 s
          (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs' ⊢; tauto))
      (edcs_adjR_disj P base).2.2
      hadjR5 hactR5
      (fun s hs' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
        rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact hfit.1 _ (by decide))
      ⟨hfit.2.2.2.2.2.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hmf6 : MaintFrame P base x.mem x6.mem := hmf5.trans (fun a ha =>
    fm6 a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by
        edcs_addr⟩)))))))
      (by intro k hk; rintro rfl; exact ha (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
      (by intro t ht; rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by
        edcs_addr, by edcs_addr⟩)))))))
      (by intro i hi; rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by
        edcs_addr, by edcs_addr⟩)))))))
      (by intro v' hv'; rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by
        edcs_addr, by edcs_addr⟩))))))))
  have hrr6 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
      i ≠ rTmp1 → x6.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' =>
    (rr6 i h1' h2' h3' h4' h5' h6').trans (hrr5 i h1' h2' h3' h4' h5' h6')
  have hf65 : ∀ a, a ≠ base + sActRCnt → a ≠ aDegHR P base + v →
      (a < aPosHR P base ∨ aInM P base ≤ a) → (a < aAdjHR P base ∨ aHK P base ≤ a) →
      (a < aActR P base ∨ aMatchR P base ≤ a) → x6.mem a = x5.mem a :=
    fun a h1' h2' h3' h4' h5' => fm6 a h1' h2'
      (fun k hk => ne_of_out h3' (by edcs_addr) (by edcs_addr))
      (fun t ht => ne_of_out h4' (by edcs_addr) (by edcs_addr))
      (fun i hi => ne_of_out h5' (by edcs_addr) (by edcs_addr))
      (fun v' hv' => ne_of_out h5' (by edcs_addr) (by edcs_addr))
  exact ⟨x4, x5, x6, fun cTail y T htail =>
    (he14 (e5.seq (e6.seq htail))).mono (by omega),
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
  have hfit := edcs_fit_all hw
  have hal := hs.inH_alive ⟨h, hh_lt⟩ hin1
  have hu_lt : u < P.nL := hu_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).1
  have hv_lt : v < P.nR := hv_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).2
  have hnumH_pos : 1 ≤ x.mem (base + sNumH) := by
    rw [hs.numH_eq]
    exact Finset.card_pos.mpr ⟨⟨h, hh_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin1⟩⟩
  have hnumH_le_g : x.mem (base + sNumH) ≤ x.mem (base + sNumG) := by
    rw [hs.numH_eq, hp.numG_eq]
    exact Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hs.inH_alive k hk
  obtain ⟨x4, x5, x6, e16, b6, hrr6, hmf6, hadjL5, hactL5, hadjR6, hactR6,
    hdu_pos5, hdu5, hdL_oth5, hadjL_pre5, hdv_pos6, hdv6, hdR_oth6, hadjR_pre6,
    mnum4, hfm14, hfm4_ite, fm5, hfm_to5, hf65⟩ :=
    exec_removeFromH_step14 hw hb h0 h1 hh_reg hu_reg hv_reg hbs_reg hhdr hp hs hh_lt hin1 hu_eq
      hv_eq
  have hhdr6 : HdrInv P base x6.mem := hmf6.hdr hhdr
  -- Step 5: maybePushScCode Left
  obtain ⟨h6_scLL, h6_scRL, h6_scSL, h6_inSL, h6_scSR, h6_inSR, h6_scDL, h6_scDR⟩ :=
    edcs_rem_sc_frame hh_lt hu_lt hv_lt hf65 hfm_to5
  have hscL6 := hs.scLStack.of_eq h6_scLL h6_scSL h6_inSL
  have hfit_diffL : Fits w (x6.mem (aScanDegL P base + u) - x6.mem (aDegHL P base + u)) := by
    have hle : x.mem (aScanDegL P base + u) ≤ P.betaScan := hs.scanDegL_le ⟨u, hu_lt⟩
    rw [h6_scDL]; exact hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.of_le (by omega)
  obtain ⟨x7, e7, b7, rr7, hscL7, hinScL_u7, hinScL_m7, hscLLen7,
    fm7⟩ := exec_maybePushScCode (w := w)
    (base := base) (scanPtr := pScanDegL) (degPtr := pDegHL) (flagPtr := pInScL)
    (stackPtr := pScStackL) (lenSlot := sScLLen) (cap := P.nL) (v := u) (gamma := P.gamma)
    (scB := aScanDegL P base) (dB := aDegHL P base) (fB := aInScL P base) (sB := aScStackL P base)
    (vReg := rU) (by decide) b6
    ((hrr6 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0)
    ((hrr6 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((hrr6 rU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_reg)
    ((hrr6 rGamma
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hg_reg)
    hu_lt ⟨hhdr6.ptr_eq (by decide) (by decide) rfl, hhdr6.ptr_eq (by decide) (by decide) rfl,
      hhdr6.ptr_eq (by decide) (by decide) rfl, hhdr6.ptr_eq (by decide) (by decide) rfl⟩
    (edcs_scStack_disj P base).1.1 (edcs_scStack_disj P base).1.2.1 (edcs_scStack_disj P base).1.2.2
    hscL6 ⟨hfit.1 _ (by decide), hfit.1 _ (by decide), hfit.1 _ (by decide),
      hfit.1 _ (by decide), hfit.1 _ (by decide)⟩
    ⟨hfit.2.2.2.2.2.2.1, hfit.2.1, hfit.2.2.2.2.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.2.2.1⟩ hfit_diffL
  have hmf7 : MaintFrame P base x.mem x7.mem := hmf6.trans (fun a ha =>
    fm7 a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by
        edcs_addr⟩))))))
      (by intro i hi; rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by
        edcs_addr⟩)))))))
  have hhdr7 : HdrInv P base x7.mem := hmf7.hdr hhdr
  have hrr7 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
      i ≠ rTmp1 → x7.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' =>
    (rr7 i h1' h2' h3').trans (hrr6 i h1' h2' h3' h4' h5' h6')
  have hf76 : ∀ a, a ≠ base + sScLLen → a ≠ aInScL P base + u →
      (a < aScStackL P base ∨ aInScL P base ≤ a) → x7.mem a = x6.mem a :=
    fun a h1' h2' h3' => fm7 a h1' h2' (fun i hi => ne_of_out h3' (by edcs_addr) (by edcs_addr))
  -- Step 6: maybePushScCode Right
  have hscR7 := hs.scRStack.of_eq
    ((hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans h6_scRL)
    (fun i hi =>
      (hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans (h6_scSR i hi))
    (fun v' hv' =>
      (hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans (h6_inSR v' hv'))
  have hfit_diffR : Fits w (x7.mem (aScanDegR P base + v) - x7.mem (aDegHR P base + v)) := by
    have h1' : x7.mem (aScanDegR P base + v) = x.mem (aScanDegR P base + v) :=
      (hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))).trans h6_scDR
    have hle : x.mem (aScanDegR P base + v) ≤ P.betaScan := hs.scanDegR_le ⟨v, hv_lt⟩
    rw [h1']; exact hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.of_le (by omega)
  obtain ⟨y, e8, by_, rry, hscRy, hinScR_vy, hinScR_my, hscRLeny,
    fmy⟩ := exec_maybePushScCode (w := w)
    (base := base) (scanPtr := pScanDegR) (degPtr := pDegHR) (flagPtr := pInScR)
    (stackPtr := pScStackR) (lenSlot := sScRLen) (cap := P.nR) (v := v) (gamma := P.gamma)
    (scB := aScanDegR P base) (dB := aDegHR P base) (fB := aInScR P base) (sB := aScStackR P base)
    (vReg := rV) (by decide) b7
    ((hrr7 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0)
    ((hrr7 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((hrr7 rV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_reg)
    ((hrr7 rGamma
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hg_reg)
    hv_lt ⟨hhdr7.ptr_eq (by decide) (by decide) rfl, hhdr7.ptr_eq (by decide) (by decide) rfl,
      hhdr7.ptr_eq (by decide) (by decide) rfl, hhdr7.ptr_eq (by decide) (by decide) rfl⟩
    (edcs_scStack_disj P base).2.1 (edcs_scStack_disj P base).2.2.1 (edcs_scStack_disj P base).2.2.2
    hscR7 ⟨hfit.1 _ (by decide), hfit.1 _ (by decide), hfit.1 _ (by decide),
      hfit.1 _ (by decide), hfit.1 _ (by decide)⟩
    ⟨hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.2.2.2.2.1,
     hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ hfit_diffR
  have he_exec : ExecWithin w removeFromHCode x y 255 :=
    (e16 _ y _ (e7.seq e8)).mono (by omega)
  clear e16 e7 e8
  have hmfy : MaintFrame P base x.mem y.mem := hmf7.trans (fun a ha =>
    fmy a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))
      (by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by
        edcs_addr⟩)))))))
      (by intro i hi; rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by
        edcs_addr, by edcs_addr⟩))))))))
  have hfy7 : ∀ a, a ≠ base + sScRLen → a ≠ aInScR P base + v →
      (a < aScStackR P base ∨ aInScR P base ≤ a) → y.mem a = x7.mem a :=
    fun a h1' h2' h3' => fmy a h1' h2' (fun i hi => ne_of_out h3' (by edcs_addr) (by edcs_addr))
  -- Summary equations
  obtain ⟨hinH_y, hnumH_y, hnumH_card⟩ := edcs_rem_inH_numH hh_lt hu_lt hv_lt hs hin1
    hfy7 hf76 hf65 fm5 hfm4_ite rfl mnum4
  obtain ⟨hL_y5, hR_y6, hov_eq⟩ := removeFromH_region_frame hh_lt hu_lt hv_lt hfy7 hf76 hf65 hfm_to5
  have hsub_y : SubgraphInv P base y.mem := edcs_sub_from_steps hs hh_lt hinH_y (Or.inl rfl)
    (fun hc => by omega) hnumH_card hmfy hL_y5 hR_y6 hadjL5 hadjR6 hactL5 hactR6
    (hs.ovLStack.of_eq (hov_eq _ (Or.inl rfl))
      (fun i hi => hov_eq _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
      (fun u' hu' => hov_eq _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))))
    (hs.ovRStack.of_eq (hov_eq _ (Or.inr (Or.inl rfl)))
      (fun i hi => hov_eq _ (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by edcs_addr⟩))))
      (fun v' hv' => hov_eq _ (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by edcs_addr⟩)))))
    (hscL7.of_eq (hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)))
      (fun i hi => hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)))
      (fun u' hu' => hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))))
    hscRy
  have hdu_pos : 1 ≤ x.mem (aDegHL P base + u) := by
    rwa [hfm14 _ (by edcs_addr) (by edcs_addr)] at hdu_pos5
  have hdv_pos : 1 ≤ x.mem (aDegHR P base + v) := by
    rwa [hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))
      (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr)] at hdv_pos6
  have hdu_y : y.mem (aDegHL P base + u) = x.mem (aDegHL P base + u) - 1 := by
    rw [hL_y5 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))), hdu5,
      hfm14 _ (by edcs_addr) (by edcs_addr)]
  have hdv_y : y.mem (aDegHR P base + v) = x.mem (aDegHR P base + v) - 1 := by
    rw [hR_y6 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))), hdv6,
      hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))
        (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr)]
  have hdL_oth : ∀ u' < P.nL, u' ≠ u → y.mem (aDegHL P base + u') = x.mem (aDegHL P base + u') :=
    fun u' hu' hne => by
      rw [hL_y5 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))), hdL_oth5 u' hu' hne,
        hfm14 _ (by edcs_addr) (by edcs_addr)]
  have hdR_oth : ∀ v' < P.nR, v' ≠ v → y.mem (aDegHR P base + v') = x.mem (aDegHR P base + v') :=
    fun v' hv' hne => by
      rw [hR_y6 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))), hdR_oth6 v' hv' hne,
        hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))
          (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr)]
  have hscL_eq : ∀ u' < P.nL, y.mem (aScanDegL P base + u') = x.mem (aScanDegL P base + u') :=
    fun u' hu' => (hL_y5 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))).trans
      (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))
        (Or.inl (by edcs_addr)) (by edcs_addr) (by edcs_addr))
  have hscR_eq : ∀ v' < P.nR, y.mem (aScanDegR P base + v') = x.mem (aScanDegR P base + v') :=
    fun v' hv' => (hR_y6 _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))).trans
      ((hf65 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))
        (Or.inl (by edcs_addr))).trans
        (hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))
          (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr)))
  have hinScL_u : P.gamma < y.mem (aScanDegL P base + u) - y.mem (aDegHL P base + u) →
      y.mem (aInScL P base + u) = 1 := fun hgt => by
    rw [hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))]
    refine hinScL_u7 ?_
    rwa [← hf76 (aScanDegL P base + u) (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)),
      ← hfy7 (aScanDegL P base + u) (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)),
      ← hf76 (aDegHL P base + u) (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)),
      ← hfy7 (aDegHL P base + u) (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))]
  have hinScR_v : P.gamma < y.mem (aScanDegR P base + v) - y.mem (aDegHR P base + v) →
      y.mem (aInScR P base + v) = 1 := fun hgt =>
    hinScR_vy (by
      rwa [← hfy7 (aScanDegR P base + v) (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr)),
        ← hfy7 (aDegHR P base + v) (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))])
  have hinScL_mono : ∀ u' < P.nL, x.mem (aInScL P base + u') = 1 → y.mem (aInScL P base + u') = 1 :=
    fun u' hu' h1' => by
      have h6 : x6.mem (aInScL P base + u') = 1 := (h6_inSL u' hu').trans h1'
      rw [hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))]
      by_cases h' : u' = u
      · subst h'; exact hinScL_m7 h6
      · rw [hf76 _ (by edcs_addr) (by omega) (Or.inr (by edcs_addr))]; exact h6
  have hscLLen_le : y.mem (base + sScLLen) ≤ x.mem (base + sScLLen) + 1 := by
    rw [hfy7 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))]; omega
  have hscRLen_le : y.mem (base + sScRLen) ≤ x.mem (base + sScRLen) + 1 := by
    have h7 : x7.mem (base + sScRLen) = x.mem (base + sScRLen) :=
      (hf76 _ (by edcs_addr) (by edcs_addr) (Or.inl (by edcs_addr))).trans h6_scRL
    omega
  have hpot_pair := potMaint_removeFromH hu_lt hv_lt (hmfy _ (by unfold MaintMod; edcs_addr))
    hnumH_y hnumH_pos hnumH_le_g hdu_pos hdv_pos hdu_y hdv_y hdL_oth hdR_oth hscL_eq hscR_eq
    (hs.scanDegL_ge ⟨u, hu_lt⟩) (hs.scanDegR_ge ⟨v, hv_lt⟩)
    (hov_eq _ (Or.inl rfl)) (hov_eq _ (Or.inr (Or.inl rfl))) hscLLen_le hscRLen_le
  refine ⟨y, he_exec, by_,
    fun i h1' h2' h3' h4' h5' h6' => (rry i h1' h2' h3').trans (hrr7 i h1' h2' h3' h4' h5' h6'),
    hmfy, hsub_y, by rw [hinH_y h hh_lt]; simp, fun k hk hne => by rw [hinH_y k hk]; simp [hne],
    hdu_pos, hdv_pos, hdu_y, hdv_y, hdL_oth, hdR_oth, hscL_eq, hscR_eq,
    fun u' hu' => hov_eq _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))),
    fun v' hv' => hov_eq _ (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by edcs_addr⟩))),
    hinScL_u, hinScR_v, hinScL_mono, ?_, hpot_pair.1, hpot_pair.2, ⟨hnumH_y, hnumH_pos⟩, ?_, ?_⟩
  · intro v' hv' h1'
    have h7 : x7.mem (aInScR P base + v') = 1 :=
      (hf76 _ (by edcs_addr) (by edcs_addr) (Or.inr
        (by edcs_addr))).trans ((h6_inSR v' hv').trans h1')
    by_cases h' : v' = v
    · subst h'; exact hinScR_my h7
    · rw [hfy7 _ (by edcs_addr) (by omega) (Or.inr (by edcs_addr))]; exact h7
  · intro q hq
    have hq_lt : u * P.betaScan + q < P.nL * P.betaScan := by
      have hp_lt : x.mem (aPosHL P base + h) < x.mem (aDegHL P base + u) := by
        have := hs.posHL_valid ⟨h, hh_lt⟩ hin1; rw [hu_eq] at this; exact this.1
      have hq_le := lt_of_lt_of_le (lt_trans hq hp_lt) (hs.degHL_le ⟨u, hu_lt⟩)
      have hmul := Nat.mul_le_mul_right P.betaScan (Nat.succ_le_of_lt hu_lt)
      have hadd := Nat.succ_mul u P.betaScan; omega
    have hq4 : q < x4.mem (aPosHL P base + h) := by
      rwa [hfm14 _ (by edcs_addr) (by edcs_addr)]
    rw [hL_y5 _ (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by edcs_addr⟩))),
      hadjL_pre5 q hq4, hfm14 _ (by edcs_addr) (by edcs_addr)]
  · intro q hq
    have hq_lt : v * P.betaScan + q < P.nR * P.betaScan := by
      have hp_lt : x.mem (aPosHR P base + h) < x.mem (aDegHR P base + v) := by
        have := hs.posHR_valid ⟨h, hh_lt⟩ hin1; rw [hv_eq] at this; exact this.1
      have hq_le := lt_of_lt_of_le (lt_trans hq hp_lt) (hs.degHR_le ⟨v, hv_lt⟩)
      have hmul := Nat.mul_le_mul_right P.betaScan (Nat.succ_le_of_lt hv_lt)
      have hadd := Nat.succ_mul v P.betaScan; omega
    have hq5 : q < x5.mem (aPosHR P base + h) := by
      rwa [hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))
        (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)) (by edcs_addr) (by edcs_addr)]
    rw [hR_y6 _ (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by edcs_addr⟩))),
      hadjR_pre6 q hq5,
      hfm_to5 _ (by edcs_addr) (by edcs_addr) (Or.inr (by edcs_addr))
        (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr)) (by edcs_addr) (by edcs_addr)]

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
  have hfit := edcs_fit_all hw
  have hfit_2b : Fits w (2 * P.betaScan) := hw.of_le (by have := P.hBeta; edcs_addr)
  set u := x.mem (aUEnd P base + h)
  set v := x.mem (aVEnd P base + h)
  have hu_lt : u < P.nL := (hp.ends_lt ⟨h, hh_lt⟩ hal).1
  have hv_lt : v < P.nR := (hp.ends_lt ⟨h, hh_lt⟩ hal).2
  have hpU : x.mem (base + pUEnd) = aUEnd P base := hhdr.ptr_eq (by decide) (by decide) rfl
  have hpV : x.mem (base + pVEnd) = aVEnd P base := hhdr.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x4, e4, m4, b4, rv4, rr4⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := pUEnd) (idxVal := h) (dst := rU) (idx := rH) (x := x)
    (by decide) (by decide) hb hh (hfit.1 _ (by decide))
    (by rw [hpU]; exact hw.of_le (by edcs_addr))
  rw [hpU] at rv4
  obtain ⟨x5, e5, m5, b5, rv5, rr5⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := pVEnd) (idxVal := h) (dst := rV) (idx := rH) (x := x4)
    (by decide) (by decide) b4 ((rr4 rH (by decide) (by decide)).trans hh)
    (hfit.1 _ (by decide)) (by rw [m4, hpV]; exact hw.of_le (by edcs_addr))
  rw [m4, hpV] at rv5
  have hm5 : x5.mem = x.mem := m5.trans m4
  have hpDL5 : x5.mem (base + pDegHL) = aDegHL P base :=
    hm5 ▸ hhdr.ptr_eq (by decide) (by decide) rfl
  have hpDR5 : x5.mem (base + pDegHR) = aDegHR P base :=
    hm5 ▸ hhdr.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x6, e6, m6, b6, rv6, rr6⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := pDegHL) (idxVal := u) (dst := rVal) (idx := rU) (x := x5)
    (by decide) (by decide) b5 ((rr5 rU (by decide) (by decide)).trans rv4)
    (hfit.1 _ (by decide)) (by rw [hpDL5]; exact hfit.2.1.of_le (by omega))
  rw [hpDL5, hm5] at rv6
  obtain ⟨x7, e7, m7, b7, rv7, rr7⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := pDegHR) (idxVal := v) (dst := rVal2) (idx := rV) (x := x6)
    (by decide) (by decide) b6 ((rr6 rV (by decide) (by decide)).trans rv5)
    (hfit.1 _ (by decide))
    (by rw [m6, hpDR5]; exact hfit.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by omega))
  rw [m6, hpDR5, hm5] at rv7
  have hrv6_7 : x7.regs rVal = x.mem (aDegHL P base + u) :=
    (rr7 rVal (by decide) (by decide)).trans rv6
  have e8 : ExecWithin w (ram[ rVal ← rVal + rVal2 ] : Code .standard 48) x7
      (x7.set rVal (x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v))) 1 := by
    refine WP.execWithin ?_
    have hf : Fits w (x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v)) := by
      have h1' : x.mem (aDegHL P base + u) ≤ P.betaScan := hs.degHL_le ⟨u, hu_lt⟩
      have h2' : x.mem (aDegHR P base + v) ≤ P.betaScan := hs.degHR_le ⟨v, hv_lt⟩
      exact hfit_2b.of_le (by omega)
    wram_exec [hrv6_7, rv7, hf]; rfl
  let x8 := x7.set rVal (x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v))
  refine ⟨x8, fun hbr => (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq hbr))))).mono (by omega),
    m7.trans (m6.trans hm5), by wram_simp [x8, b7], ?_, ?_, by wram_simp [x8], ?_⟩
  · dsimp only [x8]; simp only [Data.set, Function.update_of_ne (show rU ≠ rVal by decide)]
    rw [rr7 rU (by decide) (by decide), rr6 rU (by decide) (by decide),
      rr5 rU (by decide) (by decide)]; exact rv4
  · dsimp only [x8]; simp only [Data.set, Function.update_of_ne (show rV ≠ rVal by decide)]
    rw [rr7 rV (by decide) (by decide), rr6 rV (by decide) (by decide)]; exact rv5
  · intro i h1' h2' h3' h4' h5'
    dsimp only [x8]; simp only [Data.set, Function.update_of_ne h2']
    rw [rr7 i h1' h3', rr6 i h1' h2', rr5 i h1' h5', rr4 i h1' h4']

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
  have hneq_len : ∀ s, s ∈ ({sNumG, sNumH} : Finset ℕ) →
      m1 (base + s) = m2 (base + s) := fun s hs => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    exact fm _ (by cases isOv <;> cases isLeft <;> rcases hs with rfl | rfl <;>
      dsimp only [stackLenSlot] <;> edcs_addr)
      (by cases isOv <;> cases isLeft <;> rcases hs with rfl | rfl <;>
        dsimp only [stackFlagBase] <;> edcs_addr)
  have hDL : ∀ u : Fin P.nL, m1 (aDegHL P base + u.val) = m2 (aDegHL P base + u.val) := fun u =>
    fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by have := u.isLt; cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)
  have hDR : ∀ u : Fin P.nR, m1 (aDegHR P base + u.val) = m2 (aDegHR P base + u.val) := fun u =>
    fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by have := u.isLt; cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)
  have hSL : ∀ u : Fin P.nL, m1 (aScanDegL P base + u.val) = m2 (aScanDegL P base + u.val) :=
    fun u => fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by have := u.isLt; cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)
  have hSR : ∀ u : Fin P.nR, m1 (aScanDegR P base + u.val) = m2 (aScanDegR P base + u.val) :=
    fun u => fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by have := u.isLt; cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)
  unfold memPotMaint
  have hs1 : (∑ u : Fin P.nL, (m1 (aDegHL P base + u.val)) ^ 2) =
      ∑ u : Fin P.nL, (m2 (aDegHL P base + u.val)) ^ 2 :=
    Finset.sum_congr rfl fun u _ => by rw [hDL u]
  have hs2 : (∑ u : Fin P.nR, (m1 (aDegHR P base + u.val)) ^ 2) =
      ∑ u : Fin P.nR, (m2 (aDegHR P base + u.val)) ^ 2 :=
    Finset.sum_congr rfl fun u _ => by rw [hDR u]
  have hs3 : (∑ u : Fin P.nL, (m1 (aScanDegL P base + u.val) - m1 (aDegHL P base + u.val))) =
      ∑ u : Fin P.nL, (m2 (aScanDegL P base + u.val) - m2 (aDegHL P base + u.val)) :=
    Finset.sum_congr rfl fun u _ => by rw [hSL u, hDL u]
  have hs4 : (∑ u : Fin P.nR, (m1 (aScanDegR P base + u.val) - m1 (aDegHR P base + u.val))) =
      ∑ u : Fin P.nR, (m2 (aScanDegR P base + u.val) - m2 (aDegHR P base + u.val)) :=
    Finset.sum_congr rfl fun u _ => by rw [hSR u, hDR u]
  rw [hneq_len sNumG (by simp), hneq_len sNumH (by simp), hs1, hs2, hs3, hs4]
  cases isOv <;> cases isLeft <;>
    simp only [stackLenSlot, stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv hpos hlen fm ⊢
  · rw [fm (base + sOvLLen) (by edcs_addr) (by edcs_addr),
      fm (base + sOvRLen) (by edcs_addr) (by edcs_addr),
      fm (base + sScLLen) (by edcs_addr) (by edcs_addr), hlen]; omega
  · rw [fm (base + sOvLLen) (by edcs_addr) (by edcs_addr),
      fm (base + sOvRLen) (by edcs_addr) (by edcs_addr),
      fm (base + sScRLen) (by edcs_addr) (by edcs_addr), hlen]; omega
  · rw [fm (base + sOvLLen) (by edcs_addr) (by edcs_addr),
      fm (base + sScLLen) (by edcs_addr) (by edcs_addr),
      fm (base + sScRLen) (by edcs_addr) (by edcs_addr), hlen]
    have hmul : P.cOv * (m2 (base + sOvLLen) + (m2 (base + sOvRLen) - 1)) + P.cOv =
        P.cOv * (m2 (base + sOvLLen) + m2 (base + sOvRLen)) := by
      calc P.cOv * (m2 (base + sOvLLen) + (m2 (base + sOvRLen) - 1)) + P.cOv
          = P.cOv * ((m2 (base + sOvLLen) + (m2 (base + sOvRLen) - 1)) + 1) := by ring
        _ = P.cOv * (m2 (base + sOvLLen) + m2 (base + sOvRLen)) := by congr 1; omega
    omega
  · rw [fm (base + sOvRLen) (by edcs_addr) (by edcs_addr),
      fm (base + sScLLen) (by edcs_addr) (by edcs_addr),
      fm (base + sScRLen) (by edcs_addr) (by edcs_addr), hlen]
    have hmul : P.cOv * ((m2 (base + sOvLLen) - 1) + m2 (base + sOvRLen)) + P.cOv =
        P.cOv * (m2 (base + sOvLLen) + m2 (base + sOvRLen)) := by
      calc P.cOv * ((m2 (base + sOvLLen) - 1) + m2 (base + sOvRLen)) + P.cOv
          = P.cOv * (((m2 (base + sOvLLen) - 1) + m2 (base + sOvRLen)) + 1) := by ring
        _ = P.cOv * (m2 (base + sOvLLen) + m2 (base + sOvRLen)) := by congr 1; omega
    omega

private theorem subgraphInv_stackPop {P : Params} {base v : ℕ} (isOv isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hp : PoolInv P base m2) (hs : SubgraphInv P base m2)
    (hv : v < if isLeft then P.nL else P.nR)
    (fm : ∀ a, a ≠ base + stackLenSlot isOv isLeft → a ≠ stackFlagBase P base isOv isLeft + v →
      m1 a = m2 a)
    (hovL : StackInv P.nL (m1 (base + sOvLLen)) (fun i => m1 (aOvStackL P base + i))
      (fun u => m1 (aInOvL P base + u)))
    (hovR : StackInv P.nR (m1 (base + sOvRLen)) (fun i => m1 (aOvStackR P base + i))
      (fun u => m1 (aInOvR P base + u)))
    (hscL : StackInv P.nL (m1 (base + sScLLen)) (fun i => m1 (aScStackL P base + i))
      (fun u => m1 (aInScL P base + u)))
    (hscR : StackInv P.nR (m1 (base + sScRLen)) (fun i => m1 (aScStackR P base + i))
      (fun u => m1 (aInScR P base + u))) :
    SubgraphInv P base m1 := by
  have hneq : ∀ a, (a < base + sOvLLen ∨ (aInH P base ≤ a ∧ a < aOvStackL P base) ∨
      (aRightBase P base ≤ a ∧ a < aOvStackR P base) ∨
      (aAdjHL P base ≤ a ∧ a < aHK P base)) → m1 a = m2 a := fun a ha =>
    fm a (by cases isOv <;> cases isLeft <;>
        rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [stackLenSlot, Bool.false_eq_true, ↓reduceIte, sOvLLen, sOvRLen, sScLLen, sScRLen,
          aInH, aOvStackL, aRightBase, aOvStackR, aAdjHL, aHK, aAdjHR, aLeftBase] at * <;> omega)
      (by cases isOv <;> cases isLeft <;>
        rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte, sOvLLen, aInOvL, aInOvR, aInScL,
          aInScR, aInH, aOvStackL, aRightBase, aOvStackR, aAdjHL, aHK, aAdjHR, aLeftBase] at * <;>
        omega)
  exact SubgraphInv.of_parts
    (fun k => by
      rw [hneq _ (Or.inr (Or.inl ⟨by edcs_addr, by have := k.isLt; edcs_addr⟩))]
      exact hs.inH_bool k)
    (fun k hk => by
      rw [hneq _ (Or.inr (Or.inl ⟨by edcs_addr, by have := k.isLt; edcs_addr⟩))] at hk
      rw [fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
        (by
          have := k.isLt
          cases isOv <;> cases isLeft <;> dsimp only [stackFlagBase] <;> edcs_addr)]
      exact hs.inH_alive k hk)
    (by
      rw [hneq _ (Or.inl (by edcs_addr)), hs.numH_eq]
      exact congrArg Finset.card (Finset.filter_congr fun k _ => by
        rw [hneq _ (Or.inr (Or.inl ⟨by edcs_addr, by have := k.isLt; edcs_addr⟩))]))
    ((hs.adjLeft hp).of_eq
      (fun _ _ => hneq _ (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by edcs_addr⟩))))
      (fun _ _ => hneq _ (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))
      (fun _ _ => hneq _ (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))
      (fun _ _ => hneq _ (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))
      (fun _ _ => fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
        (by cases isOv <;> cases isLeft <;> dsimp only [stackFlagBase] <;> edcs_addr))
      (fun _ _ => hneq _ (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
    ((hs.adjRight hp).of_eq
      (fun _ _ => hneq _ (Or.inr (Or.inr (Or.inr ⟨by edcs_addr, by edcs_addr⟩))))
      (fun _ _ => hneq _ (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))
      (fun _ _ => hneq _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
      (fun _ _ => hneq _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
      (fun _ _ => fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
        (by cases isOv <;> cases isLeft <;> dsimp only [stackFlagBase] <;> edcs_addr))
      (fun _ _ => hneq _ (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
    (hs.actLeft.of_eq (hneq _ (Or.inl (by edcs_addr)))
      (fun _ _ => hneq _ (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))
      (fun _ _ => hneq _ (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))
      (fun _ _ => hneq _ (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
    (hs.actRight.of_eq (hneq _ (Or.inl (by edcs_addr)))
      (fun _ _ => hneq _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
      (fun _ _ => hneq _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))
      (fun _ _ => hneq _ (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩)))))
    hovL hovR hscL hscR

private theorem edcs_l2_scan_stackPop {P : Params} {base v : ℕ} (isOv isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hp : PoolInv P base m2) (hmaint : EDCSMaintInv P base m2)
    (hv : v < if isLeft then P.nL else P.nR)
    (fm : ∀ a, a ≠ base + stackLenSlot isOv isLeft → a ≠ stackFlagBase P base isOv isLeft + v →
      m1 a = m2 a) :
    ∀ h : Fin P.maxEdges, m1 (aAlive P base + h.val) = 1 → m1 (aInH P base + h.val) = 0 →
      P.betaScan ≤ m1 (aScanDegL P base + m1 (aUEnd P base + h.val)) +
        m1 (aScanDegR P base + m1 (aVEnd P base + h.val)) := by
  intro h hal hin
  have hal' : m2 (aAlive P base + h.val) = 1 := by
    rwa [fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by
        have := h.isLt
        cases isOv <;> cases isLeft <;> dsimp only [stackFlagBase] <;> edcs_addr)] at hal
  have hin' : m2 (aInH P base + h.val) = 0 := by
    rwa [fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by
        have := h.isLt
        cases isOv <;> cases isLeft <;> dsimp only [stackFlagBase] <;> edcs_addr)] at hin
  have hu' : m1 (aUEnd P base + h.val) = m2 (aUEnd P base + h.val) :=
    fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by have := h.isLt; cases isOv <;> cases isLeft <;> dsimp only [stackFlagBase] <;> edcs_addr)
  have hv' : m1 (aVEnd P base + h.val) = m2 (aVEnd P base + h.val) :=
    fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by have := h.isLt; cases isOv <;> cases isLeft <;> dsimp only [stackFlagBase] <;> edcs_addr)
  set u0 := m2 (aUEnd P base + h.val); set v0 := m2 (aVEnd P base + h.val)
  have hu0 : u0 < P.nL := (hp.ends_lt h hal').1
  have hv0 : v0 < P.nR := (hp.ends_lt h hal').2
  rw [hu', hv',
    fm (aScanDegL P base + u0)
      (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr),
    fm (aScanDegR P base + v0)
      (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)]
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
  have hal' : m2 (aAlive P base + h.val) = 1 := by
    rwa [fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by have := h.isLt; cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)] at hal
  have hin' : m2 (aInH P base + h.val) = 1 := by
    rwa [fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by have := h.isLt; cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)] at hin
  have hu' : m1 (aUEnd P base + h.val) = m2 (aUEnd P base + h.val) :=
    fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by have := h.isLt; cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)
  have hv' : m1 (aVEnd P base + h.val) = m2 (aVEnd P base + h.val) :=
    fm _ (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by have := h.isLt; cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)
  set u0 := m2 (aUEnd P base + h.val); set v0 := m2 (aVEnd P base + h.val)
  have hu0 : u0 < P.nL := (hp.ends_lt h hal').1
  have hv0 : v0 < P.nR := (hp.ends_lt h hal').2
  rw [hu', hv',
    fm (aDegHL P base + u0)
      (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr),
    fm (aDegHR P base + v0)
      (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)] at hgt
  exact ⟨hu', hv', hu0, hv0, hmaint.p1_queued h hal' hin' hgt⟩

private theorem edcs_p1_queued_scPop {P : Params} {base v : ℕ} (isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hp : PoolInv P base m2) (hmaint : EDCSMaintInv P base m2)
    (hv : v < if isLeft then P.nL else P.nR)
    (fm : ∀ a, a ≠ base + stackLenSlot false isLeft → a ≠ stackFlagBase P base false isLeft + v →
      m1 a = m2 a) :
    ∀ h : Fin P.maxEdges, m1 (aAlive P base + h.val) = 1 → m1 (aInH P base + h.val) = 1 →
      P.beta < m1 (aDegHL P base + m1 (aUEnd P base + h.val)) +
        m1 (aDegHR P base + m1 (aVEnd P base + h.val)) →
      m1 (aInOvL P base + m1 (aUEnd P base + h.val)) = 1 ∨
        m1 (aInOvR P base + m1 (aVEnd P base + h.val)) = 1 := by
  intro h hal hin hgt
  obtain ⟨hu', hv', hu0, hv0, hp1⟩ :=
    edcs_p1_prep_stackPop false isLeft hp hmaint hv fm h hal hin hgt
  set u0 := m2 (aUEnd P base + h.val)
  set v0 := m2 (aVEnd P base + h.val)
  rw [hu', hv',
    fm (aInOvL P base + u0) (by cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr),
    fm (aInOvR P base + v0) (by cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
      (by cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)]
  exact hp1

private theorem overfullLoopInv_stackPop {P : Params} {base v : ℕ} (isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hp : PoolInv P base m2) (hmaint : EDCSMaintInv P base m2)
    (hv : v < if isLeft then P.nL else P.nR)
    (fm : ∀ a, a ≠ base + stackLenSlot true isLeft → a ≠ stackFlagBase P base true isLeft + v →
      m1 a = m2 a) :
    overfullLoopInv isLeft P base v 0 m1 := by
  refine ⟨fun _ hq => by omega, fun h hal hin hgt => ?_,
    fun u hu => by
      rw [fm _ (by cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
          (by have := u.isLt; cases isLeft <;>
            simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr),
        fm _ (by cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
          (by have := u.isLt; cases isLeft <;>
            simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)] at hu
      rw [fm _ (by cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
        (by have := u.isLt; cases isLeft <;>
          simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)]
      exact hmaint.l1_queuedL u hu,
    fun w hw' => by
      rw [fm _ (by cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
          (by have := w.isLt; cases isLeft <;>
            simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr),
        fm _ (by cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
          (by have := w.isLt; cases isLeft <;>
            simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)] at hw'
      rw [fm _ (by cases isLeft <;> dsimp only [stackLenSlot] <;> edcs_addr)
        (by have := w.isLt; cases isLeft <;>
          simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> edcs_addr)]
      exact hmaint.l1_queuedR w hw',
    edcs_l2_scan_stackPop true isLeft hp hmaint hv fm⟩
  obtain ⟨hu', hv', hu0, hv0, hp1⟩ :=
    edcs_p1_prep_stackPop true isLeft hp hmaint hv fm h hal hin hgt
  set u0 := m2 (aUEnd P base + h.val)
  set v0 := m2 (aVEnd P base + h.val)
  cases isLeft <;>
    simp only [stackLenSlot, stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv fm ⊢
  · rw [hu', hv']
    rcases hp1 with hL | hR
    · left; rw [fm (aInOvL P base + u0) (by edcs_addr) (by edcs_addr)]; exact hL
    · by_cases heq : v0 = v
      · right; right; exact ⟨heq, Nat.zero_le _⟩
      · right; left; rw [fm (aInOvR P base + v0) (by edcs_addr) (by omega)]; exact hR
  · rw [hu', hv']
    rcases hp1 with hL | hR
    · by_cases heq : u0 = v
      · right; right; exact ⟨heq, Nat.zero_le _⟩
      · left; rw [fm (aInOvL P base + u0) (by edcs_addr) (by omega)]; exact hL
    · right; left; rw [fm (aInOvR P base + v0) (by edcs_addr) (by edcs_addr)]; exact hR

private theorem exec_overfullScanLoop {isLeft : Bool} {P : Params} {w base xV : ℕ}
    (hw : Fits w (P.wordBound base)) (hxV_lt : xV < if isLeft then P.nL else P.nR) :
    ∀ n (x : Data 48),
      x.regs rBase = base → x.regs rZero = 0 → x.regs rOne = 1 →
      x.regs rBeta = P.beta → x.regs rBetaScan = P.betaScan → x.regs rGamma = P.gamma →
      x.regs rTmp2 = xV →
      x.regs rLim = x.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV) →
      x.regs rIdx ≤ x.regs rLim → x.regs rLim - x.regs rIdx = n →
      HdrInv P base x.mem → PoolInv P base x.mem → SubgraphInv P base x.mem →
      overfullLoopInv isLeft P base xV (x.regs rIdx) x.mem →
      ∃ y T, ExecWithin w
          (.loop (.lt rIdx rLim) (overfullScanBody (if isLeft then pAdjHL else pAdjHR))) x y T ∧
        y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
        y.regs rBeta = P.beta ∧ y.regs rBetaScan = P.betaScan ∧ y.regs rGamma = P.gamma ∧
        MaintFrame P base x.mem y.mem ∧ SubgraphInv P base y.mem ∧
        EDCSMaintInv P base y.mem ∧
        T + memPotMaint P base y.mem ≤ 35 * n + 2 + memPotMaint P base x.mem := by
  have hfit := edcs_fit_all hw
  have hfit_2b : Fits w (2 * P.betaScan) :=
    hw.of_le (by have := P.hBeta; edcs_addr)
  intro n; induction n with
  | zero =>
    intro x hb h0 h1 hbt hbs hg hxV hlim hle hdiff hhdr hp hs hinv
    have hnc : ¬(Cond.lt rIdx rLim).Holds x := by rw [Cond.holds_lt]; omega
    have hidx_eq : x.regs rIdx = x.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV) :=
      by
      omega
    refine ⟨x, 2, ExecWithin.loop_exit hnc, hb, h0, h1, hbt, hbs, hg, MaintFrame.refl, hs,
      ⟨?_, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩, by omega⟩
    intro h hal hin hgt
    rcases hinv.2.1 h hal hin hgt with hL | hR | ⟨hend, hpos⟩
    · exact Or.inl hL
    · exact Or.inr hR
    · exfalso
      cases isLeft
      · have hpv := hs.posHR_valid h hin
        simp only [Bool.false_eq_true, ↓reduceIte] at hend hpos hidx_eq
        rw [hend] at hpv; omega
      · have hpv := hs.posHL_valid h hin; simp only [↓reduceIte] at hend hpos hidx_eq
        rw [hend] at hpv; omega
  | succ n ih =>
    intro x hb h0 h1 hbt hbs hg hxV hlim hle hdiff hhdr hp hs hinv
    have hlt_deg : x.regs rIdx < x.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV) :=
      by
      omega
    have hc_loop : (Cond.lt rIdx rLim).Holds x := by rw [Cond.holds_lt]; omega
    set idx := x.regs rIdx with hidx_def
    have hdeg_le : x.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV) ≤ P.betaScan := by
      cases isLeft
      · exact hs.degHR_le ⟨xV, hxV_lt⟩
      · exact hs.degHL_le ⟨xV, hxV_lt⟩
    have hslot_lt : xV * P.betaScan + idx < (if isLeft then P.nL else P.nR) * P.betaScan := by
      have h1' : (xV + 1) * P.betaScan ≤ (if isLeft then P.nL else P.nR) * P.betaScan :=
        Nat.mul_le_mul_right P.betaScan hxV_lt
      have h2' : (xV + 1) * P.betaScan = xV * P.betaScan + P.betaScan :=
        Nat.add_one_mul xV P.betaScan
      omega
    have hslot_fit : Fits w ((if isLeft then aAdjHL P base else aAdjHR P base)
      + (xV * P.betaScan + idx)) := by
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hslot_lt ⊢
        exact hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by omega)
      · simp only [↓reduceIte] at hslot_lt ⊢
        exact hfit.2.2.2.1.of_le (by omega)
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
    have e1 : ExecWithin w (ram[ rVal ← rTmp2 * rBetaScan; rVal ← rVal + rIdx ] : Code .standard 48)
        x ((x.set rVal (xV * P.betaScan)).set rVal (xV * P.betaScan + idx)) 2 := by
      refine WP.execWithin ?_
      have hf1 : Fits w (xV * P.betaScan) := hslot_fit.of_le (by omega)
      have hf2 : Fits w (xV * P.betaScan + idx) := hslot_fit.of_le (by omega)
      wram_exec [hxV, hbs, ← hidx_def, hf1, hf2]; rfl
    let x1 := (x.set rVal (xV * P.betaScan)).set rVal (xV * P.betaScan + idx)
    have hpadj : x1.mem (base + (if isLeft then pAdjHL else pAdjHR)) =
        (if isLeft then aAdjHL P base else aAdjHR P base) := by
      cases isLeft
      · exact hhdr.ptr_eq (by decide) (by decide) rfl
      · exact hhdr.ptr_eq (by decide) (by decide) rfl
    obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadArr_step (w := w) (base := base)
      (ptrSlot := if isLeft then pAdjHL else pAdjHR) (idxVal := xV * P.betaScan + idx)
      (dst := rH) (idx := rVal) (x := x1) (by decide) (by decide) (by wram_simp [x1, hb])
      (by wram_simp [x1]) (by cases isLeft <;> exact hfit.1 _ (by decide))
      (by rw [hpadj]; exact hslot_fit)
    rw [hpadj] at rv2; change x2.regs rH = _ at rv2
    have hrv2 : x2.regs rH = hEdge.val + 1 := rv2.trans hadj_eq
    have h1_2 : x2.regs rOne = 1 := (rr2 rOne (by decide) (by decide)).trans (by wram_simp [x1, h1])
    have e3 : ExecWithin w (ram[ rH ← rH - rOne ] : Code .standard 48) x2
        (x2.set rH hEdge.val) 1 := by
      refine WP.execWithin ?_
      have hf : Fits w hEdge.val :=
        hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by omega)
      wram_exec [hrv2, h1_2, hf]; simp
    let x3 := x2.set rH hEdge.val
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
      dsimp only [x3]; simp only [Data.set, Function.update_of_ne h4']
      rw [rr2 i h1' h4']; dsimp only [x1]; simp only [Data.set, Function.update_of_ne h2']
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
        rw [hrr8' rH (by decide) (by decide) (by decide) (by decide) (by decide)]; wram_simp [x3]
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
      have hlim9 : x9.regs rLim = x.regs rLim :=
        (rr9 rLim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (hrr8 rLim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      have h1_9 : x9.regs rOne = 1 :=
        (rr9 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hrr8 rOne
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
      have e10 : ExecWithin w (ram[ rLim ← rLim - rOne ] : Code .standard 48) x9
          (x9.set rLim (x.regs rLim - 1)) 1 := by
        refine WP.execWithin ?_
        have hf : Fits w (x.regs rLim - 1) :=
          hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.of_le (by omega)
        wram_exec [hlim9, h1_9, hf]; rfl
      let x10 := x9.set rLim (x.regs rLim - 1)
      have hdeg_le9 : ∀ u' < P.nL,
        x9.mem (aDegHL P base + u') ≤ x.mem (aDegHL P base + u') := fun u' hu' => by
        by_cases h' : u' = u
        · subst h'; omega
        · rw [hdLO9 u' hu' h']
      have hdegR_le9 : ∀ v' < P.nR,
        x9.mem (aDegHR P base + v') ≤ x.mem (aDegHR P base + v') := fun v' hv' => by
        by_cases h' : v' = v
        · subst h'; omega
        · rw [hdRO9 v' hv' h']
      have hlim10 : x10.regs rLim = x10.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV)
        := by
        have h1' : x10.regs rLim = x.regs rLim - 1 := by wram_simp [x10]
        rw [h1', hlim]; cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at hend_h ⊢
          have : v = xV := hend_h; subst this; exact hdv9.symm
        · simp only [↓reduceIte] at hend_h ⊢
          have : u = xV := hend_h; subst this; exact hdu9.symm
      have hidx10 : x10.regs rIdx = idx := by
        dsimp only [x10]; simp only [Data.set, Function.update_of_ne (show rIdx ≠ rLim by decide)]
        exact (rr9 rIdx
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (hrr8 rIdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      have hinv10 : overfullLoopInv isLeft P base xV (x10.regs rIdx) x9.mem := by
        rw [hidx10]
        have hq_eq : ∀ q < idx,
            x9.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + xV * P.betaScan + q) =
              x.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + xV * P.betaScan + q) := by
          intro q hq; cases isLeft
          · simp only [Bool.false_eq_true, ↓reduceIte] at hend_h hpos_h ⊢
            have : v = xV := hend_h; subst this
            simpa only [Nat.add_assoc] using hadjRpre9 q (by omega)
          · simp only [↓reduceIte] at hend_h hpos_h ⊢
            have : u = xV := hend_h; subst this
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
              have : k = k' := Fin.ext (by rw [h1'] at hk; omega)
              rw [this]; exact hs.inH_alive k' h2'
            · simp only [↓reduceIte] at hk hlt_deg
              obtain ⟨k', h1', h2', _, _⟩ := hs.adjHL_valid ⟨xV, hxV_lt⟩ q (lt_trans hq hlt_deg)
              have : k = k' := Fin.ext (by rw [h1'] at hk; omega)
              rw [this]; exact hs.inH_alive k' h2'
          have hku : x9.mem (aUEnd P base + k.val) = x.mem (aUEnd P base + k.val) :=
            hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)
          have hkv : x9.mem (aVEnd P base + k.val) = x.mem (aVEnd P base + k.val) :=
            hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)
          rw [hku, hkv]
          exact le_trans (Nat.add_le_add (hdeg_le9 _ (hp.ends_lt k hal_k).1)
            (hdegR_le9 _ (hp.ends_lt k hal_k).2)) (hinv.1 q hq k hk)
        refine ⟨hclause1, ?_, ?_, ?_, ?_⟩
        · intro k hal_k hin_k hgt_k
          have hku : x9.mem (aUEnd P base + k.val) = x.mem (aUEnd P base + k.val) :=
            hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)
          have hkv : x9.mem (aVEnd P base + k.val) = x.mem (aVEnd P base + k.val) :=
            hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)
          have hal_old : x.mem (aAlive P base + k.val) = 1 := by
            rwa [hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)] at hal_k
          have hne_h : k.val ≠ hEdge.val := fun heq => by rw [heq, hin0_9] at hin_k; omega
          have hin_old : x.mem (aInH P base + k.val) = 1 := by
            rwa [hinOth9 k.val k.isLt hne_h] at hin_k
          have hgt_old : P.beta < x.mem (aDegHL P base + x.mem (aUEnd P base + k.val)) +
              x.mem (aDegHR P base + x.mem (aVEnd P base + k.val)) := by
            rw [hku, hkv] at hgt_k
            have := hdeg_le9 _ (hp.ends_lt k hal_old).1
            have := hdegR_le9 _ (hp.ends_lt k hal_old).2; omega
          rcases hinv.2.1 k hal_old hin_old hgt_old with hL | hR | ⟨hend_k, _⟩
          · left; rw [hku, hovL9 _ (hp.ends_lt k hal_old).1]; exact hL
          · right; left; rw [hkv, hovR9 _ (hp.ends_lt k hal_old).2]; exact hR
          · right; right
            refine ⟨by cases isLeft <;> simpa [hku, hkv] using hend_k, ?_⟩
            by_contra hlt_p
            have hp_lt : x9.mem ((if isLeft then aPosHL P base else aPosHR P base) + k.val) < idx :=
              by
              omega
            have hadj_k : x9.mem ((if isLeft then aAdjHL P base else aAdjHR P base) +
                xV * P.betaScan + x9.mem ((if isLeft then aPosHL P base else aPosHR P base)
                  + k.val)) =
                k.val + 1 := by
              cases isLeft
              · have hpv := hs9.posHR_valid k hin_k
                simp only [Bool.false_eq_true, ↓reduceIte] at hend_k ⊢
                rw [hkv, hend_k] at hpv; exact hpv.2
              · have hpv := hs9.posHL_valid k hin_k; simp only [↓reduceIte] at hend_k ⊢
                rw [hku, hend_k] at hpv; exact hpv.2
            have := hclause1 _ hp_lt k hadj_k; omega
        · intro u' hgt'
          by_cases h' : u'.val = u
          · rw [h']; exact hscLu9 (by rwa [← h'])
          · rw [hscL9 u'.val u'.isLt, hdLO9 u'.val u'.isLt h'] at hgt'
            exact hscLm9 u'.val u'.isLt (hinv.2.2.1 u' hgt')
        · intro v' hgt'
          by_cases h' : v'.val = v
          · rw [h']; exact hscRv9 (by rwa [← h'])
          · rw [hscR9 v'.val v'.isLt, hdRO9 v'.val v'.isLt h'] at hgt'
            exact hscRm9 v'.val v'.isLt (hinv.2.2.2.1 v' hgt')
        · intro k hal_k hin0_k
          have hku : x9.mem (aUEnd P base + k.val) = x.mem (aUEnd P base + k.val) :=
            hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)
          have hkv : x9.mem (aVEnd P base + k.val) = x.mem (aVEnd P base + k.val) :=
            hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)
          have hal_old : x.mem (aAlive P base + k.val) = 1 := by
            rwa [hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)] at hal_k
          rw [hku, hkv, hscL9 _ (hp.ends_lt k hal_old).1, hscR9 _ (hp.ends_lt k hal_old).2]
          by_cases hkh : k.val = hEdge.val
          · rw [hkh, ← hu_def, ← hv_def]
            have h1' : x.mem (aDegHL P base + u) ≤ x.mem (aScanDegL P base + u) :=
              hs.scanDegL_ge ⟨u, hu_lt⟩
            have h2' : x.mem (aDegHR P base + v) ≤ x.mem (aScanDegR P base + v) :=
              hs.scanDegR_ge ⟨v, hv_lt⟩
            have := P.hBeta; omega
          · have hin0_old : x.mem (aInH P base + k.val) = 0 := by
              rwa [hinOth9 k.val k.isLt hkh] at hin0_k
            exact hinv.2.2.2.2 k hal_old hin0_old
      obtain ⟨y, T, he_rest, by_, h0y, h1y, hbty, hbsy, hgy, hmfy, hsy, hmy, hpoty⟩ :=
        ih x10 (by wram_simp [x10, b9])
          (by dsimp only [x10]; simp only [Data.set, Function.update_of_ne (show rZero ≠ rLim by
            decide)]
              exact (rr9 rZero
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hrr8 rZero
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide)).trans h0))
          (by dsimp only [x10]; simp only [Data.set, Function.update_of_ne (show rOne ≠ rLim by
            decide)]; exact h1_9)
          (by dsimp only [x10]; simp only [Data.set, Function.update_of_ne (show rBeta ≠ rLim by
            decide)]
              exact (rr9 rBeta
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hrr8 rBeta
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide)).trans hbt))
          (by dsimp only [x10]; simp only [Data.set, Function.update_of_ne (show rBetaScan ≠ rLim by
            decide)]
              exact (rr9 rBetaScan
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hrr8 rBetaScan
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide)).trans hbs))
          (by dsimp only [x10]; simp only [Data.set, Function.update_of_ne (show rGamma ≠ rLim by
            decide)]
              exact (rr9 rGamma
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hrr8 rGamma
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide)).trans hg))
          (by dsimp only [x10]; simp only [Data.set, Function.update_of_ne (show rTmp2 ≠ rLim by
            decide)]
              exact (rr9 rTmp2
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hrr8 rTmp2
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide)).trans hxV))
          hlim10 (by rw [hidx10]; change idx ≤ x.regs rLim - 1; omega)
          (by rw [hidx10]; change (x.regs rLim - 1) - idx = n; omega)
          (hmf9.hdr hhdr) (hmf9.pool hp) hs9 hinv10
      have he_body : ExecWithin w (overfullScanBody (if isLeft then pAdjHL else pAdjHR))
        x x10 286 :=
        (he_wrap ((e9.seq e10).branch_pos hc_br)).mono (by omega)
      refine ⟨y, 286 + T + 2, ExecWithin.loop_iter hc_loop he_body he_rest, by_, h0y, h1y, hbty,
        hbsy, hgy,
        hmf9.trans hmfy, hsy, hmy, ?_⟩
      have := hpot9 hgt
      change T + memPotMaint P base y.mem ≤ 35 * n + 2 + memPotMaint P base x9.mem at hpoty; omega
    · have hnc_br : ¬(Cond.lt rBeta rVal).Holds x8 := by
        rw [Cond.holds_lt,
          hrr8 rBeta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbt,
          hrVal8]
        exact hgt
      have hidx8 : x8.regs rIdx = idx :=
        hrr8 rIdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h1_8 : x8.regs rOne = 1 :=
        (hrr8 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
      have e9 : ExecWithin w (ram[ rIdx ← rIdx + rOne ] : Code .standard 48) x8
          (x8.set rIdx (idx + 1)) 1 := by
        refine WP.execWithin ?_
        have hf : Fits w (idx + 1) :=
          hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.of_le (by omega)
        wram_exec [hidx8, h1_8, hf]; rfl
      let x9 := x8.set rIdx (idx + 1)
      have hm9 : x9.mem = x.mem := hm8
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
            subst hk_eq; rw [← hu_def, ← hv_def]; omega
        · rcases hinv.2.1 k hal_k hin_k hgt_k with hL | hR | ⟨hend_k, hpos_k⟩
          · exact Or.inl hL
          · exact Or.inr (Or.inl hR)
          · right; right; refine ⟨hend_k, ?_⟩
            by_contra hlt_p
            have hpe : x.mem ((if isLeft then aPosHL P base else aPosHR P base) + k.val) = idx := by
              omega
            have hadj_k : x.mem ((if isLeft then aAdjHL P base else aAdjHR P base) +
                (xV * P.betaScan + idx)) = k.val + 1 := by
              cases isLeft
              · have hpv := hs.posHR_valid k hin_k
                simp only [Bool.false_eq_true, ↓reduceIte] at hend_k hpe ⊢
                rw [hend_k, hpe] at hpv; simpa only [Nat.add_assoc] using hpv.2
              · have hpv := hs.posHL_valid k hin_k; simp only [↓reduceIte] at hend_k hpe ⊢
                rw [hend_k, hpe] at hpv; simpa only [Nat.add_assoc] using hpv.2
            have hk_eq : k = hEdge := Fin.ext (by omega)
            subst hk_eq; rw [← hu_def, ← hv_def] at hgt_k; omega
      obtain ⟨y, T, he_rest, by_, h0y, h1y, hbty, hbsy, hgy, hmfy, hsy, hmy, hpoty⟩ :=
        ih x9 (by wram_simp [x9, b8])
          (by dsimp only [x9]; simp only [Data.set, Function.update_of_ne (show rZero ≠ rIdx by
            decide)]
              exact (hrr8 rZero
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0)
          (by dsimp only [x9]; simp only [Data.set, Function.update_of_ne (show rOne ≠ rIdx by
            decide)]; exact h1_8)
          (by dsimp only [x9]; simp only [Data.set, Function.update_of_ne (show rBeta ≠ rIdx by
            decide)]
              exact (hrr8 rBeta
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbt)
          (by dsimp only [x9]; simp only [Data.set, Function.update_of_ne (show rBetaScan ≠ rIdx by
            decide)]
              exact (hrr8 rBetaScan
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbs)
          (by dsimp only [x9]; simp only [Data.set, Function.update_of_ne (show rGamma ≠ rIdx by
            decide)]
              exact (hrr8 rGamma
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hg)
          (by
            dsimp only [x9]
            simp only [Data.set, Function.update_of_ne (show rTmp2 ≠ rIdx by decide)]
            exact (hrr8 rTmp2
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hxV)
          (by
            rw [hm9]
            dsimp only [x9]
            simp only [Data.set, Function.update_of_ne (show rLim ≠ rIdx by decide)]
            exact (hrr8 rLim
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hlim)
          (by
            dsimp only [x9]
            simp only [Data.set, Function.update_self,
              Function.update_of_ne (show rLim ≠ rIdx by decide)]
            rw [hrr8 rLim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            omega)
          (by
            dsimp only [x9]
            simp only [Data.set, Function.update_self,
              Function.update_of_ne (show rLim ≠ rIdx by decide)]
            rw [hrr8 rLim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            omega)
          (hm9 ▸ hhdr) (hm9 ▸ hp) (hm9 ▸ hs) (by rw [hm9]; simpa [x9] using hinv9)
      rw [hm9] at hmfy hpoty
      have he_body : ExecWithin w (overfullScanBody (if isLeft then pAdjHL else pAdjHR)) x x9 32 :=
        (he_wrap (e9.branch_neg hnc_br)).mono (by omega)
      exact ⟨y, 32 + T + 2, ExecWithin.loop_iter hc_loop he_body he_rest, by_, h0y, h1y, hbty, hbsy,
        hgy,
        hmfy, hsy, hmy, by omega⟩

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
  have hfit := edcs_fit_all hw
  have hpop : ∃ x1 : Data 48,
      ExecWithin w (popStackCode (if isLeft then pInOvL else pInOvR)
        (if isLeft then pOvStackL else pOvStackR)
          (if isLeft then sOvLLen else sOvRLen) rTmp2) x x1 18 ∧
      x1.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rTmp2 → x1.regs i = x.regs i) ∧
      x1.regs rTmp2 < (if isLeft then P.nL else P.nR) ∧
      MaintFrame P base x.mem x1.mem ∧ SubgraphInv P base x1.mem ∧
      overfullLoopInv isLeft P base (x1.regs rTmp2) 0 x1.mem ∧
      memPotMaint P base x1.mem + P.cOv = memPotMaint P base x.mem := by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      obtain ⟨x1, e1, b1, rr1, _, hv_lt, hlen1, hst1, hfl0, fm1⟩ := exec_popStackCode (w := w)
        (base := base) (flagPtr := pInOvR) (stackPtr := pOvStackR) (lenSlot := sOvRLen)
        (cap := P.nR) (sB := aOvStackR P base) (fB := aInOvR P base) (dst := rTmp2)
        (by decide) hb h0 h1 hpos (hhdr.ptr_eq (by decide) (by decide) rfl)
        (hhdr.ptr_eq (by decide) (by decide) rfl) (fun _ _ _ _ => by edcs_addr)
        (fun _ _ => ⟨by edcs_addr, by edcs_addr⟩)
        (fun _ _ => ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩) hs.ovRStack
        ⟨hfit.1 _ (by decide), hfit.1 _ (by decide), hfit.1 _ (by decide)⟩
        ⟨hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      have hmf1 : MaintFrame P base x.mem x1.mem := fun a ha =>
        fm1 a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))
          (by
            rintro rfl
            exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by edcs_addr, by edcs_addr⟩)))))))
      have hsub1 : SubgraphInv P base x1.mem := subgraphInv_stackPop true false hp hs hv_lt fm1
        (hs.ovLStack.of_eq (fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))) hst1
        (hs.scLStack.of_eq (fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr)))
        (hs.scRStack.of_eq (fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr)))
      have hinv1 := overfullLoopInv_stackPop false hp hmaint hv_lt fm1
      have hpot1 := memPotMaint_stackPop true false hv_lt hpos hlen1 fm1
      exact ⟨x1, e1, b1, rr1, hv_lt, hmf1, hsub1, hinv1, hpot1⟩
    · simp only [↓reduceIte] at hpos ⊢
      obtain ⟨x1, e1, b1, rr1, _, hv_lt, hlen1, hst1, hfl0, fm1⟩ := exec_popStackCode (w := w)
        (base := base) (flagPtr := pInOvL) (stackPtr := pOvStackL) (lenSlot := sOvLLen)
        (cap := P.nL) (sB := aOvStackL P base) (fB := aInOvL P base) (dst := rTmp2)
        (by decide) hb h0 h1 hpos (hhdr.ptr_eq (by decide) (by decide) rfl)
        (hhdr.ptr_eq (by decide) (by decide) rfl) (fun _ _ _ _ => by edcs_addr)
        (fun _ _ => ⟨by edcs_addr, by edcs_addr⟩)
        (fun _ _ => ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩) hs.ovLStack
        ⟨hfit.1 _ (by decide), hfit.1 _ (by decide), hfit.1 _ (by decide)⟩
        ⟨hfit.2.2.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.1⟩
      have hmf1 : MaintFrame P base x.mem x1.mem := fun a ha =>
        fm1 a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))
          (by
            rintro rfl
            exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))))
      have hsub1 : SubgraphInv P base x1.mem := subgraphInv_stackPop true true hp hs hv_lt fm1 hst1
        (hs.ovRStack.of_eq (fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr)))
        (hs.scLStack.of_eq (fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr)))
        (hs.scRStack.of_eq (fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr)))
      have hinv1 := overfullLoopInv_stackPop true hp hmaint hv_lt fm1
      have hpot1 := memPotMaint_stackPop true true hv_lt hpos hlen1 fm1
      exact ⟨x1, e1, b1, rr1, hv_lt, hmf1, hsub1, hinv1, hpot1⟩
  obtain ⟨x1, e1, b1, rr1, hv_lt, hmf1, hsub1, hinv1, hpot1⟩ := hpop
  have h0_1 : x1.regs rZero = 0 := (rr1 rZero (by decide) (by decide) (by decide)).trans h0
  have e2 : ExecWithin w (ram[ rIdx ← rZero ] : Code .standard 48) x1 (x1.set rIdx 0) 1 := by
    refine WP.execWithin ?_; wram_exec [h0_1]; rfl
  let x2 := x1.set rIdx 0
  have hhdr1 : HdrInv P base x1.mem := hmf1.hdr hhdr
  have hpdeg : x2.mem (base + if isLeft then pDegHL else pDegHR) =
      if isLeft then aDegHL P base else aDegHR P base := by
    cases isLeft
    · exact hhdr1.ptr_eq (by decide) (by decide) rfl
    · exact hhdr1.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x3, e3, m3, b3, rv3, rr3⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := if isLeft then pDegHL else pDegHR) (idxVal := x1.regs rTmp2)
    (dst := rLim) (idx := rTmp2) (x := x2) (by decide) (by decide) (by wram_simp [x2, b1])
    (by wram_simp [x2]) (by cases isLeft <;> exact hfit.1 _ (by decide))
    (by
      rw [hpdeg]
      cases isLeft
      { simp only [Bool.false_eq_true,
        ↓reduceIte] at hv_lt ⊢; exact hfit.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by omega) }
      { simp only [↓reduceIte] at hv_lt ⊢; exact hfit.2.1.of_le (by omega) })
  rw [hpdeg] at rv3
  have hdeg_le : x3.regs rLim ≤ P.betaScan := by
    rw [rv3]; cases isLeft
    · exact hsub1.degHR_le ⟨x1.regs rTmp2, hv_lt⟩
    · exact hsub1.degHL_le ⟨x1.regs rTmp2, hv_lt⟩
  obtain ⟨y, T, e4, by_, h0y, h1y, hbty, hbsy, hgy, hmf4, hsy, hmy, hpot4⟩ :=
    exec_overfullScanLoop (isLeft := isLeft) (P := P) (w := w) (base := base) (xV := x1.regs rTmp2)
      hw hv_lt (x3.regs rLim) x3 b3
      ((rr3 rZero (by decide) (by decide)).trans (by wram_simp [x2, h0_1]))
      ((rr3 rOne (by decide) (by decide)).trans
        (by wram_simp [x2, (rr1 rOne (by decide) (by decide) (by decide)).trans h1]))
      ((rr3 rBeta (by decide) (by decide)).trans
        (by wram_simp [x2, (rr1 rBeta (by decide) (by decide) (by decide)).trans hbt]))
      ((rr3 rBetaScan (by decide) (by decide)).trans
        (by wram_simp [x2, (rr1 rBetaScan (by decide) (by decide) (by decide)).trans hbs]))
      ((rr3 rGamma (by decide) (by decide)).trans
        (by wram_simp [x2, (rr1 rGamma (by decide) (by decide) (by decide)).trans hg]))
      ((rr3 rTmp2 (by decide) (by decide)).trans (by wram_simp [x2]))
      (by rw [m3]; exact rv3)
        (by rw [rr3 rIdx (by decide) (by decide)]; wram_simp [x2]; exact Nat.zero_le _)
      (by rw [rr3 rIdx (by decide) (by decide)]; wram_simp [x2])
      (m3 ▸ hhdr1) (m3 ▸ hmf1.pool hp) (m3 ▸ hsub1)
      (by rw [rr3 rIdx (by decide) (by decide), m3]; simpa [x2] using hinv1)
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
    (hw : Fits w (P.wordBound base)) :
    ∀ (suf : List ℕ) (x : Data 48),
      suf.Nodup →
      (∀ h ∈ suf, h < P.maxEdges ∧ x.mem (aAlive P base + h) = 1) →
      x.regs rEdge = optSucc suf.head? →
      (∀ i (hi : i < suf.length),
        x.mem ((if isLeft then aNextL P base else aNextR P base) + suf[i]) =
          optSucc suf[i + 1]?) →
      x.regs rBase = base → x.regs rZero = 0 → x.regs rOne = 1 →
      x.regs rBeta = P.beta → x.regs rBetaScan = P.betaScan → x.regs rGamma = P.gamma →
      HdrInv P base x.mem → PoolInv P base x.mem → SubgraphInv P base x.mem →
      scanLoopInv P base suf x.mem →
      ∃ y T, ExecWithin w
          (.loop (.lt rZero rEdge) (scanGEdgesBody (if isLeft then pNextL else pNextR))) x y T ∧
        y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
        y.regs rBeta = P.beta ∧ y.regs rBetaScan = P.betaScan ∧ y.regs rGamma = P.gamma ∧
        MaintFrame P base x.mem y.mem ∧ SubgraphInv P base y.mem ∧ EDCSMaintInv P base y.mem ∧
        T + memPotMaint P base y.mem ≤ 40 * suf.length + 2 + memPotMaint P base x.mem := by
  have hfit := edcs_fit_all hw
  have hfit_2b : Fits w (2 * P.betaScan) := hw.of_le (by have := P.hBeta; edcs_addr)
  intro suf; induction suf with
  | nil =>
    intro x _ _ hedge _ hb h0 h1 hbt hbs hg _ _ hs hinv
    have hnc : ¬(Cond.lt rZero rEdge).Holds x := by rw [Cond.holds_lt, h0, hedge]; simp [optSucc]
    exact ⟨x, 2, ExecWithin.loop_exit hnc, hb, h0, h1, hbt, hbs, hg, MaintFrame.refl, hs,
      ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun h hal hin => hinv.2.2.2 h hal hin (by simp)⟩, by simp⟩
  | cons h rest ih =>
    intro x hnd hmem hedge hnext hb h0 h1 hbt hbs hg hhdr hp hs hinv
    have hh_lt : h < P.maxEdges := (hmem h (by simp)).1
    have hal_h : x.mem (aAlive P base + h) = 1 := (hmem h (by simp)).2
    have hnot_rest : h ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hnext_h : x.mem ((if isLeft then aNextL P base else aNextR P base) + h) =
        optSucc rest.head? := by
      have := hnext 0 (by simp)
      cases rest <;> simpa using this
    have hc_loop : (Cond.lt rZero rEdge).Holds x := by
      rw [Cond.holds_lt, h0, hedge]; simp [optSucc]
    -- Step 1: rH ← rEdge - rOne
    have hedge' : x.regs rEdge = h + 1 := by simpa [optSucc] using hedge
    have e1 : ExecWithin w (ram[ rH ← rEdge - rOne ] : Code .standard 48) x (x.set rH h) 1 := by
      refine WP.execWithin ?_
      have hf : Fits w h := hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by omega)
      wram_exec [hedge', h1, hf]; simp
    let x1 := x.set rH h
    have hpN : x1.mem (base + if isLeft then pNextL else pNextR) =
        if isLeft then aNextL P base else aNextR P base := by
      cases isLeft
      · exact hhdr.ptr_eq (by decide) (by decide) rfl
      · exact hhdr.ptr_eq (by decide) (by decide) rfl
    have hfitN : Fits w ((if isLeft then aNextL P base else aNextR P base) + h) := by
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hw.of_le (by edcs_addr)
      · simp only [↓reduceIte]; exact hw.of_le (by edcs_addr)
    obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadArr_step (w := w) (base := base)
      (ptrSlot := if isLeft then pNextL else pNextR) (idxVal := h) (dst := rNext) (idx := rH)
      (x := x1) (by decide) (by decide) (by wram_simp [x1, hb]) (by wram_simp [x1])
      (by cases isLeft <;> exact hfit.1 _ (by decide)) (by rw [hpN]; exact hfitN)
    rw [hpN] at rv2; dsimp only [x1, Data.set_mem] at rv2; rw [hnext_h] at rv2
    have hpinH2 : x2.mem (base + pInH) = aInH P base := m2 ▸ hhdr.ptr_eq (by decide) (by decide) rfl
    obtain ⟨x3, e3, m3, b3, rv3, rr3⟩ := exec_loadArr_step (w := w) (base := base)
      (ptrSlot := pInH) (idxVal := h) (dst := rVal) (idx := rH) (x := x2)
      (by decide) (by decide) b2 ((rr2 rH (by decide) (by decide)).trans (by wram_simp [x1]))
      (hfit.1 _
        (by decide))
          (by rw [hpinH2]; exact hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by omega))
    rw [hpinH2, m2] at rv3; dsimp only [x1, Data.set_mem] at rv3
    have hm3 : x3.mem = x.mem := m3.trans m2
    have hrr3 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rH → i ≠ rNext → x3.regs i = x.regs i :=
      fun i h1' h2' h3' h4' => by
        rw [rr3 i h1' h2', rr2 i h1' h4']
        dsimp only [x1]; simp only [Data.set, Function.update_of_ne h3']
    have hrNext3 : x3.regs rNext = optSucc rest.head? :=
      (rr3 rNext (by decide) (by decide)).trans rv2
    have h0_3 : x3.regs rZero = 0 :=
      (hrr3 rZero (by decide) (by decide) (by decide) (by decide)).trans h0
    -- Branch on inH[h] = 0
    have hstep : ∃ x4 T4, ExecWithin w
        (.branch (.eq rVal rZero)
          (.seq (loadArr rU pUEnd rH) (.seq (loadArr rV pVEnd rH)
            (.seq (loadArr rVal pDegHL rU) (.seq (loadArr rVal2 pDegHR rV)
              (.seq (ram[ rVal ← rVal + rVal2 ])
                (.branch (.lt rVal rBetaScan) addToHCode (ram[ rVal ← rVal ])))))))
          (ram[ rVal ← rVal ])) x3 x4 T4 ∧
        x4.regs rBase = base ∧ x4.regs rZero = 0 ∧ x4.regs rOne = 1 ∧
        x4.regs rBeta = P.beta ∧ x4.regs rBetaScan = P.betaScan ∧ x4.regs rGamma = P.gamma ∧
        x4.regs rNext = optSucc rest.head? ∧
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
        by_cases hlt : x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v) < P.betaScan
        · have hc_lt : (Cond.lt rVal rBetaScan).Holds x8 := by
            rw [Cond.holds_lt,
              hrr8 rBetaScan (by decide) (by decide) (by decide) (by decide) (by decide),
              hrr3 rBetaScan (by decide) (by decide) (by decide) (by decide), hbs, hrVal8]
            exact hlt
          obtain ⟨x9, e9, b9, rr9, hmf9, hs9, hin1_9, hinOth9, hdu9, hdv9, hdLO9, hdRO9,
              hscL9, hscR9, hovLu9, hovRv9, hovLm9, hovRm9, hscLm9, hscRm9, hpot9⟩ :=
            exec_addToHCode hw (x := x8) b8
              ((hrr8 rZero (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_3)
              ((hrr8 rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hrr3 rOne (by decide) (by decide) (by decide) (by decide)).trans h1))
              ((hrr8 rH (by decide) (by decide) (by decide) (by decide) (by decide)).trans hh3)
              hu8 hv8
              ((hrr8 rBetaScan (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hrr3 rBetaScan (by decide) (by decide) (by decide) (by decide)).trans hbs))
              (hm8 ▸ hhdr) (hm8 ▸ hp) (hm8 ▸ hs) hh_lt (hm8 ▸ hal_h) (hm8 ▸ hin0)
              (hm8 ▸ rfl) (hm8 ▸ rfl) (by rw [hm8]; omega) (by rw [hm8]; omega)
          rw [hm8] at hmf9 hinOth9 hdu9 hdv9 hdLO9 hdRO9 hscL9 hscR9 hovLm9 hovRm9
          rw [hm8] at hscLm9 hscRm9 hpot9
          have hinv9 : scanLoopInv P base rest x9.mem := by
            refine ⟨fun k hal_k hin_k hgt_k => ?_, fun u' hu' => ?_, fun v' hv' => ?_,
              fun k hal_k hin0_k hnot => ?_⟩
            · have hku : x9.mem (aUEnd P base + k.val) = x.mem (aUEnd P base + k.val) :=
                hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)
              have hkv : x9.mem (aVEnd P base + k.val) = x.mem (aVEnd P base + k.val) :=
                hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)
              have hal_old : x.mem (aAlive P base + k.val) = 1 := by
                rwa [hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)] at hal_k
              rw [hku, hkv] at hgt_k ⊢
              by_cases hku_eq : x.mem (aUEnd P base + k.val) = u
              · left; rw [hku_eq]; exact hovLu9
              · by_cases hkv_eq : x.mem (aVEnd P base + k.val) = v
                · right; rw [hkv_eq]; exact hovRv9
                · have hkh : k.val ≠ h := fun heq => hku_eq (by rw [heq])
                  have hin_old : x.mem (aInH P base + k.val) = 1 := by
                    rwa [hinOth9 k.val k.isLt hkh] at hin_k
                  rw [hdLO9 _ (hp.ends_lt k hal_old).1 hku_eq,
                    hdRO9 _ (hp.ends_lt k hal_old).2 hkv_eq] at hgt_k
                  rcases hinv.1 k hal_old hin_old hgt_k with hL | hR
                  · exact Or.inl (hovLm9 _ (hp.ends_lt k hal_old).1 hL)
                  · exact Or.inr (hovRm9 _ (hp.ends_lt k hal_old).2 hR)
            · rw [hscLm9 u'.val u'.isLt]
              exact hinv.2.1 u' (lt_of_lt_of_le hu' (hscL9 u'.val u'.isLt).2)
            · rw [hscRm9 v'.val v'.isLt]
              exact hinv.2.2.1 v' (lt_of_lt_of_le hv' (hscR9 v'.val v'.isLt).2)
            · have hkh : k.val ≠ h := fun heq => by rw [heq, hin1_9] at hin0_k; omega
              have hku : x9.mem (aUEnd P base + k.val) = x.mem (aUEnd P base + k.val) :=
                hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)
              have hkv : x9.mem (aVEnd P base + k.val) = x.mem (aVEnd P base + k.val) :=
                hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)
              have hal_old : x.mem (aAlive P base + k.val) = 1 := by
                rwa [hmf9 _ (by unfold MaintMod; have := k.isLt; edcs_addr)] at hal_k
              have hin0_old : x.mem (aInH P base + k.val) = 0 := by
                rwa [hinOth9 k.val k.isLt hkh] at hin0_k
              rw [hku, hkv]
              exact le_trans (hinv.2.2.2 k hal_old hin0_old (by simp [hkh, hnot]))
                (Nat.add_le_add (hscL9 _ (hp.ends_lt k hal_old).1).1
                  (hscR9 _ (hp.ends_lt k hal_old).2).1)
          have hpot9' := hpot9 hlt
          exact ⟨x9, 223, ((he_wrap (e9.branch_pos hc_lt)).branch_pos hc_eq).mono (by omega), b9,
            (rr9 rZero (by decide) (by decide) (by decide) (by decide)).trans
              ((hrr8 rZero (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_3),
            (rr9 rOne (by decide) (by decide) (by decide) (by decide)).trans
              ((hrr8 rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hrr3 rOne (by decide) (by decide) (by decide) (by decide)).trans h1)),
            (rr9 rBeta (by decide) (by decide) (by decide) (by decide)).trans
              ((hrr8 rBeta (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hrr3 rBeta (by decide) (by decide) (by decide) (by decide)).trans hbt)),
            (rr9 rBetaScan (by decide) (by decide) (by decide) (by decide)).trans
              ((hrr8 rBetaScan (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hrr3 rBetaScan (by decide) (by decide) (by decide) (by decide)).trans hbs)),
            (rr9 rGamma (by decide) (by decide) (by decide) (by decide)).trans
              ((hrr8 rGamma (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hrr3 rGamma (by decide) (by decide) (by decide) (by decide)).trans hg)),
            (rr9 rNext (by decide) (by decide) (by decide) (by decide)).trans
              ((hrr8 rNext
                (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrNext3),
            hmf9, hs9, hinv9, by omega⟩
        · have hnc_lt : ¬(Cond.lt rVal rBetaScan).Holds x8 := by
            rw [Cond.holds_lt,
              hrr8 rBetaScan (by decide) (by decide) (by decide) (by decide) (by decide),
              hrr3 rBetaScan (by decide) (by decide) (by decide) (by decide), hbs, hrVal8]
            exact hlt
          have e9 := exec_noop_reg (w := w) rVal x8
          have hinv8 : scanLoopInv P base rest x.mem := by
            refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun k hal_k hin0_k hnot => ?_⟩
            by_cases hkh : k.val = h
            · rw [hkh, ← hu_def, ← hv_def]
              have h1' : x.mem (aDegHL P base + u) ≤ x.mem (aScanDegL P base + u) :=
                hs.scanDegL_ge ⟨u, hu_lt⟩
              have h2' : x.mem (aDegHR P base + v) ≤ x.mem (aScanDegR P base + v) :=
                hs.scanDegR_ge ⟨v, hv_lt⟩
              omega
            · exact hinv.2.2.2 k hal_k hin0_k (by simp [hkh, hnot])
          exact ⟨x8, 25, ((he_wrap (e9.branch_neg hnc_lt)).branch_pos hc_eq).mono (by omega), b8,
            (hrr8 rZero (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_3,
            (hrr8 rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hrr3 rOne (by decide) (by decide) (by decide) (by decide)).trans h1),
            (hrr8 rBeta (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hrr3 rBeta (by decide) (by decide) (by decide) (by decide)).trans hbt),
            (hrr8 rBetaScan (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hrr3 rBetaScan (by decide) (by decide) (by decide) (by decide)).trans hbs),
            (hrr8 rGamma (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hrr3 rGamma (by decide) (by decide) (by decide) (by decide)).trans hg),
            (hrr8 rNext (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrNext3,
            hm8.symm ▸ MaintFrame.refl, hm8 ▸ hs, hm8 ▸ hinv8, by rw [hm8]; omega⟩
      · dsimp only at hin1
        have hnc_eq : ¬(Cond.eq rVal rZero).Holds x3 := by
          rw [Cond.holds_eq, rv3, hin1, h0_3]; omega
        have e4 := exec_noop_reg (w := w) rVal x3
        have hinv3 : scanLoopInv P base rest x.mem :=
          ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun k hal_k hin0_k hnot => by
            have hkh : k.val ≠ h := fun heq => by rw [heq, hin1] at hin0_k; omega
            exact hinv.2.2.2 k hal_k hin0_k (by simp [hkh, hnot])⟩
        exact ⟨x3, 3, (e4.branch_neg hnc_eq).mono (by omega), b3, h0_3,
          (hrr3 rOne (by decide) (by decide) (by decide) (by decide)).trans h1,
          (hrr3 rBeta (by decide) (by decide) (by decide) (by decide)).trans hbt,
          (hrr3 rBetaScan (by decide) (by decide) (by decide) (by decide)).trans hbs,
          (hrr3 rGamma (by decide) (by decide) (by decide) (by decide)).trans hg, hrNext3,
          hm3.symm ▸ MaintFrame.refl, hm3 ▸ hs, hm3 ▸ hinv3, by rw [hm3]; omega⟩
    obtain ⟨x4, T4, e4, b4, h0_4, h1_4, hbt4, hbs4, hg4, hrNext4, hmf4, hs4, hinv4, hpot4⟩ := hstep
    have e5 : ExecWithin w (ram[ rEdge ← rNext ] : Code .standard 48) x4
        (x4.set rEdge (optSucc rest.head?)) 1 := by
      refine WP.execWithin ?_; wram_exec [hrNext4]; rfl
    let x5 := x4.set rEdge (optSucc rest.head?)
    have hmem_rest : ∀ k ∈ rest, k < P.maxEdges ∧ x5.mem (aAlive P base + k) = 1 := fun k hk => by
      have hm := hmem k (by simp [hk])
      exact ⟨hm.1, (hmf4 _ (by unfold MaintMod; have := hm.1; edcs_addr)).trans hm.2⟩
    have hnext_rest : ∀ i (hi : i < rest.length),
        x5.mem ((if isLeft then aNextL P base else aNextR P base) + rest[i])
          = optSucc rest[i + 1]? := by
      intro i hi
      have hk := (hmem_rest rest[i] (List.getElem_mem hi)).1
      have h1' : x5.mem ((if isLeft then aNextL P base else aNextR P base) + rest[i]) =
          x.mem ((if isLeft then aNextL P base else aNextR P base) + rest[i]) :=
        hmf4 _
          (by
            unfold MaintMod
            cases isLeft
            { simp only [Bool.false_eq_true, ↓reduceIte]; edcs_addr }
            { simp only [↓reduceIte]; edcs_addr })
      rw [h1']
      have hn1 := hnext (i + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ, List.getElem?_cons_succ] using hn1
    obtain ⟨y, T, he_rest, by_, h0y, h1y, hbty, hbsy, hgy, hmfy, hsy, hmy, hpoty⟩ :=
      ih x5 hnd_rest hmem_rest (by wram_simp [x5]) hnext_rest
        (by wram_simp [x5, b4]) (by wram_simp [x5, h0_4]) (by wram_simp [x5, h1_4])
        (by wram_simp [x5, hbt4]) (by wram_simp [x5, hbs4]) (by wram_simp [x5, hg4])
        (hmf4.hdr hhdr) (hmf4.pool hp) hs4 hinv4
    dsimp only [x5, Data.set_mem] at hmfy hpoty
    have he_body : ExecWithin w (scanGEdgesBody (if isLeft then pNextL else pNextR)) x x5 (12 + T4)
      :=
      (e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono (by omega)
    exact ⟨y, (12 + T4) + T + 2, ExecWithin.loop_iter hc_loop he_body he_rest, by_, h0y, h1y, hbty,
      hbsy, hgy,
      hmf4.trans hmfy, hsy, hmy, by simp only [List.length_cons]; omega⟩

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
  have hfit := edcs_fit_all hw
  -- Step 1: pop from scStackL/R
  have hpop : ∃ x1 : Data 48,
      ExecWithin w (popStackCode (if isLeft then pInScL else pInScR)
        (if isLeft then pScStackL else pScStackR)
          (if isLeft then sScLLen else sScRLen) rTmp2) x x1 18 ∧
      x1.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rTmp2 → x1.regs i = x.regs i) ∧
      x1.regs rTmp2 < (if isLeft then P.nL else P.nR) ∧
      MaintFrame P base x.mem x1.mem ∧ SubgraphInv P base x1.mem ∧
      (∀ u : Fin P.nL, (isLeft = true → u.val ≠ x1.regs rTmp2) →
        P.gamma < x1.mem (aScanDegL P base + u.val) - x1.mem (aDegHL P base + u.val) →
        x1.mem (aInScL P base + u.val) = 1) ∧
      (∀ v : Fin P.nR, (isLeft = false → v.val ≠ x1.regs rTmp2) →
        P.gamma < x1.mem (aScanDegR P base + v.val) - x1.mem (aDegHR P base + v.val) →
        x1.mem (aInScR P base + v.val) = 1) ∧
      (∀ h : Fin P.maxEdges, x1.mem (aAlive P base + h.val) = 1 → x1.mem (aInH P base + h.val) = 1 →
        P.beta < x1.mem (aDegHL P base + x1.mem (aUEnd P base + h.val)) +
          x1.mem (aDegHR P base + x1.mem (aVEnd P base + h.val)) →
        x1.mem (aInOvL P base + x1.mem (aUEnd P base + h.val)) = 1 ∨
          x1.mem (aInOvR P base + x1.mem (aVEnd P base + h.val)) = 1) ∧
      (∀ h : Fin P.maxEdges, x1.mem (aAlive P base + h.val) = 1 → x1.mem (aInH P base + h.val) = 0 →
        P.betaScan ≤ x1.mem (aScanDegL P base + x1.mem (aUEnd P base + h.val)) +
          x1.mem (aScanDegR P base + x1.mem (aVEnd P base + h.val))) ∧
      memPotMaint P base x1.mem + 80 = memPotMaint P base x.mem := by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      obtain ⟨x1, e1, b1, rr1, _, hv_lt, hlen1, hst1, _, fm1⟩ := exec_popStackCode (w := w)
        (base := base) (flagPtr := pInScR) (stackPtr := pScStackR) (lenSlot := sScRLen)
        (cap := P.nR) (sB := aScStackR P base) (fB := aInScR P base) (dst := rTmp2)
        (by decide) hb h0 h1 hpos (hhdr.ptr_eq (by decide) (by decide) rfl)
        (hhdr.ptr_eq (by decide) (by decide) rfl) (fun _ _ _ _ => by edcs_addr)
        (fun _ _ => ⟨by edcs_addr, by edcs_addr⟩)
        (fun _ _ => ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩) hs.scRStack
        ⟨hfit.1 _ (by decide), hfit.1 _ (by decide), hfit.1 _ (by decide)⟩
        ⟨hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      have hmf1 : MaintFrame P base x.mem x1.mem := fun a ha =>
        fm1 a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))
          (by
            rintro rfl
            exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by edcs_addr, by edcs_addr⟩)))))))
      have hsub1 : SubgraphInv P base x1.mem := subgraphInv_stackPop false false hp hs hv_lt fm1
        (hs.ovLStack.of_eq (fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr)))
        (hs.ovRStack.of_eq (fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr)))
        (hs.scLStack.of_eq (fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))) hst1
      have hpot1 := memPotMaint_stackPop false false hv_lt hpos hlen1 fm1
      refine ⟨x1, e1, b1, rr1, hv_lt, hmf1, hsub1,
        fun u _ hu => by
          rw [fm1 (aScanDegL P base + u.val) (by edcs_addr) (by have := u.isLt; edcs_addr),
            fm1 (aDegHL P base + u.val) (by edcs_addr) (by have := u.isLt; edcs_addr)] at hu
          rw [fm1 (aInScL P base + u.val) (by edcs_addr) (by have := u.isLt; edcs_addr)]
          exact hmaint.l1_queuedL u hu,
        fun v hne hv => by
          rw [fm1 (aScanDegR P base + v.val) (by edcs_addr) (by have := v.isLt; edcs_addr),
            fm1 (aDegHR P base + v.val) (by edcs_addr) (by have := v.isLt; edcs_addr)] at hv
          rw [fm1 (aInScR P base + v.val) (by edcs_addr) (fun hc =>
            hne trivial (Nat.add_left_cancel hc))]
          exact hmaint.l1_queuedR v hv,
        edcs_p1_queued_scPop false hp hmaint hv_lt fm1,
        edcs_l2_scan_stackPop false false hp hmaint hv_lt fm1, hpot1⟩
    · simp only [↓reduceIte] at hpos ⊢
      obtain ⟨x1, e1, b1, rr1, _, hv_lt, hlen1, hst1, _, fm1⟩ := exec_popStackCode (w := w)
        (base := base) (flagPtr := pInScL) (stackPtr := pScStackL) (lenSlot := sScLLen)
        (cap := P.nL) (sB := aScStackL P base) (fB := aInScL P base) (dst := rTmp2)
        (by decide) hb h0 h1 hpos (hhdr.ptr_eq (by decide) (by decide) rfl)
        (hhdr.ptr_eq (by decide) (by decide) rfl) (fun _ _ _ _ => by edcs_addr)
        (fun _ _ => ⟨by edcs_addr, by edcs_addr⟩)
        (fun _ _ => ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩) hs.scLStack
        ⟨hfit.1 _ (by decide), hfit.1 _ (by decide), hfit.1 _ (by decide)⟩
        ⟨hfit.2.2.2.2.2.2.2.2.2.2.1, hfit.2.2.2.2.2.2.2.2.2.1⟩
      have hmf1 : MaintFrame P base x.mem x1.mem := fun a ha =>
        fm1 a (by rintro rfl; exact ha (Or.inl ⟨by edcs_addr, by edcs_addr⟩))
          (by
            rintro rfl
            exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))))
      have hsub1 : SubgraphInv P base x1.mem := subgraphInv_stackPop false true hp hs hv_lt fm1
        (hs.ovLStack.of_eq (fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr)))
        (hs.ovRStack.of_eq (fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))) hst1
        (hs.scRStack.of_eq (fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
          (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr)))
      have hpot1 := memPotMaint_stackPop false true hv_lt hpos hlen1 fm1
      refine ⟨x1, e1, b1, rr1, hv_lt, hmf1, hsub1,
        fun u hne hu => by
          rw [fm1 (aScanDegL P base + u.val) (by edcs_addr) (by have := u.isLt; edcs_addr),
            fm1 (aDegHL P base + u.val) (by edcs_addr) (by have := u.isLt; edcs_addr)] at hu
          rw [fm1 (aInScL P base + u.val) (by edcs_addr) (fun hc =>
            hne trivial (Nat.add_left_cancel hc))]
          exact hmaint.l1_queuedL u hu,
        fun v _ hv => by
          rw [fm1 (aScanDegR P base + v.val) (by edcs_addr) (by have := v.isLt; edcs_addr),
            fm1 (aDegHR P base + v.val) (by edcs_addr) (by have := v.isLt; edcs_addr)] at hv
          rw [fm1 (aInScR P base + v.val) (by edcs_addr) (by have := v.isLt; edcs_addr)]
          exact hmaint.l1_queuedR v hv,
        edcs_p1_queued_scPop true hp hmaint hv_lt fm1,
        edcs_l2_scan_stackPop false true hp hmaint hv_lt fm1, hpot1⟩
  obtain ⟨x1, e1, b1, rr1, hv_lt, hmf1, hsub1, hl1L, hl1R, hp1, hl2, hpot1⟩ := hpop
  set xV := x1.regs rTmp2 with hxV_def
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
    (x := x1) (by decide) (by decide) b1 rfl (by cases isLeft <;> exact hfit.1 _ (by decide))
    (by
      rw [hpsc1]
      cases isLeft
      { simp only [Bool.false_eq_true,
        ↓reduceIte] at hv_lt ⊢; exact hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by omega) }
      { simp only [↓reduceIte] at hv_lt ⊢; exact hfit.2.2.2.2.2.2.1.of_le (by omega) })
  rw [hpsc1] at rv2
  obtain ⟨x3, e3, m3, b3, rv3, rr3⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := if isLeft then pDegHL else pDegHR) (idxVal := xV) (dst := rVal2) (idx := rTmp2)
    (x := x2) (by decide) (by decide) b2 ((rr2 rTmp2 (by decide) (by decide)).trans rfl)
    (by cases isLeft <;> exact hfit.1 _ (by decide))
    (by
      rw [m2, hpd1]
      cases isLeft
      { simp only [Bool.false_eq_true,
        ↓reduceIte] at hv_lt ⊢; exact hfit.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by omega) }
      { simp only [↓reduceIte] at hv_lt ⊢; exact hfit.2.1.of_le (by omega) })
  rw [m2, hpd1] at rv3
  have hm3 : x3.mem = x1.mem := m3.trans m2
  have hrv2_3 : x3.regs rVal = x1.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + xV)
    :=
    (rr3 rVal (by decide) (by decide)).trans rv2
  have hsc_le : x1.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + xV)
    ≤ P.betaScan := by
    cases isLeft
    · exact hsub1.scanDegR_le ⟨xV, hv_lt⟩
    · exact hsub1.scanDegL_le ⟨xV, hv_lt⟩
  have e4 : ExecWithin w (ram[ rVal ← rVal - rVal2 ] : Code .standard 48) x3
      (x3.set rVal (x1.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + xV) -
        x1.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV))) 1 := by
    refine WP.execWithin ?_
    have hf : Fits w (x1.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + xV) -
        x1.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV)) :=
      hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.of_le (by omega)
    wram_exec [hrv2_3, rv3, hf]; rfl
  let x4 := x3.set rVal (x1.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + xV) -
    x1.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV))
  have hrr4 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → x4.regs i = x1.regs i :=
    fun i h1' h2' h3' => by
      dsimp only [x4]; simp only [Data.set, Function.update_of_ne h2']
      exact (rr3 i h1' h3').trans (rr2 i h1' h2')
  have hg4 : x4.regs rGamma = P.gamma :=
    (hrr4 rGamma (by decide) (by decide) (by decide)).trans
      ((rr1 rGamma (by decide) (by decide) (by decide)).trans hg)
  by_cases hgt : P.gamma < x1.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + xV) -
      x1.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV)
  · have hc_gt : (Cond.lt rGamma rVal).Holds x4 := by rw [Cond.holds_lt, hg4]; simpa [x4] using hgt
    obtain ⟨x5, e5, b5, rr5, msc5, fm5⟩ := exec_storeArr_step (w := w) (base := base)
      (ptrSlot := if isLeft then pScanDegL else pScanDegR) (idxVal := xV)
      (val := x1.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV))
      (idx := rTmp2) (src := rVal2) (x := x4) (by decide) (by decide) (by wram_simp [x4, b3])
      ((hrr4 rTmp2 (by decide) (by decide) (by decide)).trans rfl)
      (by dsimp only [x4]; simp only [Data.set, Function.update_of_ne (show rVal2 ≠ rVal by
        decide)]; exact rv3)
      (by cases isLeft <;> exact hfit.1 _ (by decide))
      (by
        rw [show x4.mem = x1.mem from hm3, hpsc1]
        cases isLeft
        { simp only [Bool.false_eq_true,
          ↓reduceIte] at hv_lt ⊢; exact hfit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by omega) }
        { simp only [↓reduceIte] at hv_lt ⊢; exact hfit.2.2.2.2.2.2.1.of_le (by omega) })
    rw [show x4.mem = x1.mem from hm3, hpsc1] at msc5 fm5
    have hmf5 : MaintFrame P base x1.mem x5.mem := fun a ha =>
      fm5 a
        (by rintro rfl; exact ha (by
          cases isLeft
          { simp only [Bool.false_eq_true,
            ↓reduceIte] at hv_lt ⊢
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by edcs_addr, by edcs_addr⟩))))) }
          { simp only [↓reduceIte] at hv_lt ⊢; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by
            edcs_addr, by edcs_addr⟩))) }))
    have hhdr5 := hmf5.hdr hhdr1
    have hphead5 : x5.mem (base + if isLeft then pHeadL else pHeadR) =
        if isLeft then aHeadL P base else aHeadR P base := by
      cases isLeft <;> exact hhdr5.ptr_eq (by decide) (by decide) rfl
    obtain ⟨x6, e6, m6, b6, rv6, rr6⟩ := exec_loadArr_step (w := w) (base := base)
      (ptrSlot := if isLeft then pHeadL else pHeadR) (idxVal := xV) (dst := rEdge) (idx := rTmp2)
      (x := x5) (by decide) (by decide) b5
      ((rr5 rTmp2 (by decide)).trans ((hrr4 rTmp2 (by decide) (by decide) (by decide)).trans rfl))
      (by cases isLeft <;> exact hfit.1 _ (by decide))
      (by
        rw [hphead5]
        cases isLeft
        { simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢; exact hw.of_le (by edcs_addr) }
        { simp only [↓reduceIte] at hv_lt ⊢; exact hw.of_le (by edcs_addr) })
    rw [hphead5] at rv6
    have hm6 : x6.mem = x5.mem := m6
    -- Obtain DLChain for xV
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
            obtain ⟨h, rfl, hal, _⟩ := (hm k).mp hk; exact (hp5.ends_lt h hal).1)
          (fun a ha b hb heq => by
            obtain ⟨ha', rfl, hala, hva⟩ := (hm a).mp ha
            obtain ⟨hb', rfl, halb, hvb⟩ := (hm b).mp hb
            exact congrArg Fin.val (hp5.simple ha' hb' hala halb heq (hva.trans hvb.symm)))
        exact ⟨xs, hch, hm, le_trans hlen (le_max_left _ _)⟩
      · obtain ⟨xs, hch, hm⟩ := hp5.listL ⟨xV, hv_lt⟩
        have hlen := hch.length_le_of_inj (cap := P.nR) (f := fun k => x5.mem (aVEnd P base + k))
          (fun k hk => by
            obtain ⟨h, rfl, hal, _⟩ := (hm k).mp hk; exact (hp5.ends_lt h hal).2)
          (fun a ha b hb heq => by
            obtain ⟨ha', rfl, hala, hua⟩ := (hm a).mp ha
            obtain ⟨hb', rfl, halb, hub⟩ := (hm b).mp hb
            exact congrArg Fin.val (hp5.simple ha' hb' hala halb (hua.trans hub.symm) heq))
        exact ⟨xs, hch, hm, le_trans hlen (le_max_right _ _)⟩
    have hfm5_out : ∀ a, (a < aScanDegL P base ∨ aActL P base ≤ a) →
        (a < aScanDegR P base ∨ aActR P base ≤ a) → x5.mem a = x1.mem a := fun a hL hR =>
      fm5 a
        (by
          cases isLeft
          { simp only [Bool.false_eq_true,
            ↓reduceIte] at hv_lt ⊢; exact ne_of_out hR (by edcs_addr) (by edcs_addr) }
          { simp only [↓reduceIte] at hv_lt ⊢; exact ne_of_out hL (by edcs_addr) (by edcs_addr) })
    have hsub5 : SubgraphInv P base x5.mem := by
      refine SubgraphInv.of_parts
        (fun k =>
          by
            rw [hfm5_out _ (Or.inl (by have := k.isLt; edcs_addr)) (Or.inl
              (by have := k.isLt; edcs_addr))]
            exact hsub1.inH_bool k)
        (fun k hk =>
          by
            rw [hfm5_out _ (Or.inl (by have := k.isLt; edcs_addr)) (Or.inl
              (by have := k.isLt; edcs_addr))] at hk
            rw [hfm5_out _ (Or.inl (by have := k.isLt; edcs_addr)) (Or.inl
              (by have := k.isLt; edcs_addr))]
            exact hsub1.inH_alive k hk)
        (by
          rw [hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)), hsub1.numH_eq]
          exact congrArg Finset.card (Finset.filter_congr fun k _ => by
            rw [hfm5_out _ (Or.inl (by have := k.isLt; edcs_addr))
              (Or.inl (by have := k.isLt; edcs_addr))]))
        ?_ ?_
        (hsub1.actLeft.of_eq (hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))))
        (hsub1.actRight.of_eq (hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))))
        (hsub1.ovLStack.of_eq (hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))))
        (hsub1.ovRStack.of_eq (hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr))))
        (hsub1.scLStack.of_eq (hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))))
        (hsub1.scRStack.of_eq (hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr)))
          (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr))))
      · have hL := hsub1.adjLeft hp1_pool
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at fm5 hv_lt
          exact hL.of_eq (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr)))
            (fun _ _ => hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
            (fun _ _ => hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
            (fun _ _ => fm5 _ (by edcs_addr))
            (fun _ _ => hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
            (fun _ _ => hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
        · simp only [↓reduceIte] at fm5 msc5 hv_lt
          refine ⟨fun u hu =>
            by
              rw [hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))]; exact hL.deg_le u hu,
            fun u hu => by
              rw [hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))]
              by_cases h' : u = xV
              · subst h'; rw [msc5]
              · rw [fm5 _ (by omega)]; exact hL.scan_ge u hu,
            fun u hu => by
              by_cases h' : u = xV
              · subst h'; rw [msc5]; exact hL.deg_le xV hu
              · rw [fm5 _ (by omega)]; exact hL.scan_le u hu,
            fun u hu q hq => by
              rw [hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))] at hq
              obtain ⟨k, hk, h1', h2', h3', h4'⟩ := hL.adj_valid u hu q hq
              exact ⟨k, hk,
                (hfm5_out _ (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr))).trans h1',
                (hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))).trans h2',
                (hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))).trans h3',
                (hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))).trans h4'⟩,
            fun k hk hin => by
              rw [hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))] at hin
              obtain ⟨he1, he2, he3⟩ := hL.pos_valid k hk hin
              set u0 := x1.mem (aUEnd P base + k)
              rw [hfm5_out (aUEnd P base + k) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)),
                hfm5_out (aPosHL P base + k) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)),
                hfm5_out (aDegHL P base + u0) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)),
                hfm5_out (aAdjHL P base + _) (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr))]
              exact ⟨he1, he2, he3⟩⟩
      · have hR := hsub1.adjRight hp1_pool
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at fm5 msc5 hv_lt
          refine ⟨fun v hv =>
            by
              rw [hfm5_out _ (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))]; exact hR.deg_le v hv,
            fun v hv => by
              rw [hfm5_out _ (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))]
              by_cases h' : v = xV
              · subst h'; rw [msc5]
              · rw [fm5 _ (by omega)]; exact hR.scan_ge v hv,
            fun v hv => by
              by_cases h' : v = xV
              · subst h'; rw [msc5]; exact hR.deg_le xV hv
              · rw [fm5 _ (by omega)]; exact hR.scan_le v hv,
            fun v hv q hq => by
              rw [hfm5_out _ (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))] at hq
              obtain ⟨k, hk, h1', h2', h3', h4'⟩ := hR.adj_valid v hv q hq
              exact ⟨k, hk,
                (hfm5_out _ (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr))).trans h1',
                (hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))).trans h2',
                (hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))).trans h3',
                (hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))).trans h4'⟩,
            fun k hk hin => by
              rw [hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))] at hin
              obtain ⟨he1, he2, he3⟩ := hR.pos_valid k hk hin
              set v0 := x1.mem (aVEnd P base + k)
              rw [hfm5_out (aVEnd P base + k) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)),
                hfm5_out (aPosHR P base + k) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)),
                hfm5_out (aDegHR P base + v0) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)),
                hfm5_out (aAdjHR P base + _) (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr))]
              exact ⟨he1, he2, he3⟩⟩
        · simp only [↓reduceIte] at fm5 hv_lt
          exact hR.of_eq (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr)))
            (fun _ _ => hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
            (fun _ _ => hfm5_out _ (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)))
            (fun _ _ => fm5 _ (by edcs_addr))
            (fun _ _ => hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
            (fun _ _ => hfm5_out _ (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)))
    have hinv5 : scanLoopInv P base xs x5.mem := by
      refine ⟨fun h hal hin hgt => ?_, fun u hu => ?_, fun v hv => ?_, fun h hal hin hnot => ?_⟩
      · have hal' : x1.mem (aAlive P base + h.val) = 1 := by
          rwa [hfm5_out _ (Or.inl (by have := h.isLt; edcs_addr)) (Or.inl
            (by have := h.isLt; edcs_addr))] at hal
        have hin' : x1.mem (aInH P base + h.val) = 1 := by
          rwa [hfm5_out _ (Or.inl (by have := h.isLt; edcs_addr)) (Or.inl
            (by have := h.isLt; edcs_addr))] at hin
        have hu' : x5.mem (aUEnd P base + h.val) = x1.mem (aUEnd P base + h.val) :=
          hfm5_out _ (Or.inl (by have := h.isLt; edcs_addr)) (Or.inl (by have := h.isLt; edcs_addr))
        have hv' : x5.mem (aVEnd P base + h.val) = x1.mem (aVEnd P base + h.val) :=
          hfm5_out _ (Or.inl (by have := h.isLt; edcs_addr)) (Or.inl (by have := h.isLt; edcs_addr))
        set u0 := x1.mem (aUEnd P base + h.val); set v0 := x1.mem (aVEnd P base + h.val)
        have hu0 : u0 < P.nL := (hp1_pool.ends_lt h hal').1
        have hv0 : v0 < P.nR := (hp1_pool.ends_lt h hal').2
        rw [hu', hv', hfm5_out (aDegHL P base + u0) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)),
          hfm5_out (aDegHR P base + v0) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr))] at hgt
        rw [hu', hv', hfm5_out (aInOvL P base + u0) (Or.inr (by edcs_addr)) (Or.inl (by edcs_addr)),
          hfm5_out (aInOvR P base + v0) (Or.inr (by edcs_addr)) (Or.inr (by edcs_addr))]
        exact hp1 h hal' hin' hgt
      · rw [hfm5_out (aDegHL P base + u.val) (Or.inl (by have := u.isLt; edcs_addr)) (Or.inl
          (by have := u.isLt; edcs_addr))] at hu
        rw [hfm5_out (aInScL P base + u.val) (Or.inr (by have := u.isLt; edcs_addr)) (Or.inl
          (by have := u.isLt; edcs_addr))]
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at fm5 hv_lt
          rw [fm5 (aScanDegL P base + u.val) (by have := u.isLt; edcs_addr)] at hu
          exact hl1L u (by simp) hu
        · simp only [↓reduceIte] at fm5 msc5 hv_lt
          by_cases h' : u.val = xV
          · rw [h', msc5] at hu; omega
          · rw [fm5 (aScanDegL P base + u.val) (by omega)] at hu; exact hl1L u (fun _ => h') hu
      · rw [hfm5_out (aDegHR P base + v.val) (Or.inr (by have := v.isLt; edcs_addr)) (Or.inl
          (by have := v.isLt; edcs_addr))] at hv
        rw [hfm5_out (aInScR P base + v.val) (Or.inr (by have := v.isLt; edcs_addr)) (Or.inr
          (by have := v.isLt; edcs_addr))]
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at fm5 msc5 hv_lt
          by_cases h' : v.val = xV
          · rw [h', msc5] at hv; omega
          · rw [fm5 (aScanDegR P base + v.val) (by omega)] at hv; exact hl1R v (fun _ => h') hv
        · simp only [↓reduceIte] at fm5 hv_lt
          rw [fm5 (aScanDegR P base + v.val) (by have := v.isLt; edcs_addr)] at hv
          exact hl1R v (by simp) hv
      · have hne_end : x5.mem ((if isLeft then aUEnd P base else aVEnd P base) + h.val) ≠ xV :=
          fun heq => hnot ((hmem_xs h.val).mpr ⟨h, rfl, hal, heq⟩)
        have hal' : x1.mem (aAlive P base + h.val) = 1 := by
          rwa [hfm5_out _ (Or.inl (by have := h.isLt; edcs_addr)) (Or.inl
            (by have := h.isLt; edcs_addr))] at hal
        have hin' : x1.mem (aInH P base + h.val) = 0 := by
          rwa [hfm5_out _ (Or.inl (by have := h.isLt; edcs_addr)) (Or.inl
            (by have := h.isLt; edcs_addr))] at hin
        have hu' : x5.mem (aUEnd P base + h.val) = x1.mem (aUEnd P base + h.val) :=
          hfm5_out _ (Or.inl (by have := h.isLt; edcs_addr)) (Or.inl (by have := h.isLt; edcs_addr))
        have hv' : x5.mem (aVEnd P base + h.val) = x1.mem (aVEnd P base + h.val) :=
          hfm5_out _ (Or.inl (by have := h.isLt; edcs_addr)) (Or.inl (by have := h.isLt; edcs_addr))
        set u0 := x1.mem (aUEnd P base + h.val); set v0 := x1.mem (aVEnd P base + h.val)
        have hu0 : u0 < P.nL := (hp1_pool.ends_lt h hal').1
        have hv0 : v0 < P.nR := (hp1_pool.ends_lt h hal').2
        rw [hu', hv']
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at hne_end fm5 hv_lt; rw [hv'] at hne_end
          rw [fm5 (aScanDegL P base + u0) (by edcs_addr), fm5 (aScanDegR P base + v0) (by omega)]
          exact hl2 h hal' hin'
        · simp only [↓reduceIte] at hne_end fm5 hv_lt; rw [hu'] at hne_end
          rw [fm5 (aScanDegL P base + u0) (by omega), fm5 (aScanDegR P base + v0) (by edcs_addr)]
          exact hl2 h hal' hin'
    have hpot5 : memPotMaint P base x5.mem + P.cSc * (P.gamma + 1) ≤ memPotMaint P base x1.mem := by
      unfold memPotMaint
      rw [hfm5_out (base + sNumG) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)),
        hfm5_out (base + sNumH) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)),
        hfm5_out (base + sOvLLen) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)),
        hfm5_out (base + sOvRLen) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)),
        hfm5_out (base + sScLLen) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr)),
        hfm5_out (base + sScRLen) (Or.inl (by edcs_addr)) (Or.inl (by edcs_addr))]
      have hs1 : (∑ u : Fin P.nL, (x5.mem (aDegHL P base + u.val)) ^ 2) = ∑ u : Fin P.nL,
        (x1.mem (aDegHL P base + u.val)) ^ 2 :=
        Finset.sum_congr rfl fun u _ =>
          by rw [hfm5_out _ (Or.inl (by have := u.isLt; edcs_addr)) (Or.inl (by
            have := u.isLt; edcs_addr))]
      have hs2 : (∑ v : Fin P.nR, (x5.mem (aDegHR P base + v.val)) ^ 2) = ∑ v : Fin P.nR,
        (x1.mem (aDegHR P base + v.val)) ^ 2 :=
        Finset.sum_congr rfl fun v _ =>
          by rw [hfm5_out _ (Or.inr (by have := v.isLt; edcs_addr)) (Or.inl (by
            have := v.isLt; edcs_addr))]
      rw [hs1, hs2]
      have hsc_drop : ((∑ u : Fin P.nL,
        (x5.mem (aScanDegL P base + u.val) - x5.mem (aDegHL P base + u.val))) +
          (∑ v : Fin P.nR,
            (x5.mem (aScanDegR P base + v.val) - x5.mem (aDegHR P base + v.val)))) + (P.gamma + 1) ≤
          (∑ u : Fin P.nL, (x1.mem (aScanDegL P base + u.val) - x1.mem (aDegHL P base + u.val))) +
          (∑ v : Fin P.nR,
            (x1.mem (aScanDegR P base + v.val) - x1.mem (aDegHR P base + v.val))) := by
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at fm5 msc5 hv_lt hgt
          have hL : (∑ u : Fin P.nL,
            (x5.mem (aScanDegL P base + u.val) - x5.mem (aDegHL P base + u.val))) =
              ∑ u : Fin P.nL,
                (x1.mem (aScanDegL P base + u.val) - x1.mem (aDegHL P base + u.val)) :=
            Finset.sum_congr rfl fun u _ =>
              by rw [fm5 _ (by have := u.isLt; edcs_addr), fm5 _ (by have := u.isLt; edcs_addr)]
          have heq : (∑ v : Fin P.nR,
            (x5.mem (aScanDegR P base + v.val) - x5.mem (aDegHR P base + v.val))) =
              ∑ v : Fin P.nR,
                (if v = ⟨xV,
                  hv_lt⟩ then 0 else x1.mem (aScanDegR P base + v.val)
                    - x1.mem (aDegHR P base + v.val)) :=
            Finset.sum_congr rfl fun v _ => by
              by_cases h' : v = ⟨xV, hv_lt⟩
              · subst h'
                simp only [↓reduceIte, msc5, fm5 (aDegHR P base + xV) (by edcs_addr), Nat.sub_self]
              · simp only [h', ↓reduceIte,
                  fm5 (aScanDegR P base + v.val) (fun hc => h' (Fin.ext (Nat.add_left_cancel hc))),
                  fm5 (aDegHR P base + v.val) (by have := v.isLt; edcs_addr)]
          have hsat := sum_update_at (fun v : Fin P.nR =>
            x1.mem (aScanDegR P base + v.val) - x1.mem (aDegHR P base + v.val)) ⟨xV, hv_lt⟩ 0
          dsimp only at hsat; omega
        · simp only [↓reduceIte] at fm5 msc5 hv_lt hgt
          have hR : (∑ v : Fin P.nR,
            (x5.mem (aScanDegR P base + v.val) - x5.mem (aDegHR P base + v.val))) =
              ∑ v : Fin P.nR,
                (x1.mem (aScanDegR P base + v.val) - x1.mem (aDegHR P base + v.val)) :=
            Finset.sum_congr rfl fun v _ =>
              by rw [fm5 _ (by have := v.isLt; edcs_addr), fm5 _ (by have := v.isLt; edcs_addr)]
          have heq : (∑ u : Fin P.nL,
            (x5.mem (aScanDegL P base + u.val) - x5.mem (aDegHL P base + u.val))) =
              ∑ u : Fin P.nL,
                (if u = ⟨xV,
                  hv_lt⟩ then 0 else x1.mem (aScanDegL P base + u.val)
                    - x1.mem (aDegHL P base + u.val)) :=
            Finset.sum_congr rfl fun u _ => by
              by_cases h' : u = ⟨xV, hv_lt⟩
              · subst h'
                simp only [↓reduceIte, msc5, fm5 (aDegHL P base + xV) (by edcs_addr), Nat.sub_self]
              · simp only [h', ↓reduceIte,
                  fm5 (aScanDegL P base + u.val) (fun hc => h' (Fin.ext (Nat.add_left_cancel hc))),
                  fm5 (aDegHL P base + u.val) (by have := u.isLt; edcs_addr)]
          have hsat := sum_update_at (fun u : Fin P.nL =>
            x1.mem (aScanDegL P base + u.val) - x1.mem (aDegHL P base + u.val)) ⟨xV, hv_lt⟩ 0
          dsimp only at hsat; omega
      have hmul := Nat.mul_le_mul_left P.cSc hsc_drop; rw [Nat.mul_add] at hmul; omega
    obtain ⟨y, T, e7, by_, h0y, h1y, hbty, hbsy, hgy, hmf7, hsy, hmy, hpot7⟩ :=
      exec_scanGEdgesLoop (isLeft := isLeft) hw xs x6 hch.nodup
        (fun k hk =>
          by obtain ⟨h, rfl, hal, _⟩ := (hmem_xs k).mp hk; exact ⟨h.isLt, by rw [hm6]; exact hal⟩)
        (by rw [rv6, hch.head_eq]; cases xs <;> rfl)
        (fun i hi => by
          rw [hm6, hch.next_eq i hi]
          by_cases hlt : i + 1 < xs.length
          · simp [hlt, optSucc]
          · simp [hlt, optSucc])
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
        ((rr6 rGamma (by decide) (by decide)).trans ((rr5 rGamma (by decide)).trans (hg4)))
        (hm6 ▸ hhdr5) (hm6 ▸ hmf5.pool hp1_pool) (hm6 ▸ hsub5) (hm6 ▸ hinv5)
    rw [hm6] at hmf7 hpot7
    have hcSc := cSc_mul_gamma_succ_ge P
    have hcScF : P.cScFull = 60 * P.maxSide + 100 := rfl
    refine ⟨y, 18 + (5 + (5 + (1 + ((5 + (5 + T)) + 1)))), ?_, by_, h0y, h1y, hbty, hbsy, hgy,
      hmf1.trans (hmf5.trans hmf7), hsy, hmy, by omega⟩
    cases isLeft <;> exact e1.seq (e2.seq (e3.seq (e4.seq ((e5.seq (e6.seq e7)).branch_pos hc_gt))))
  · have hnc_gt : ¬(Cond.lt rGamma rVal).Holds x4 := by
      rw [Cond.holds_lt, hg4]; simpa [x4] using hgt
    have e5 := exec_noop_reg (w := w) rVal x4
    have hm_x1 : EDCSMaintInv P base x1.mem := by
      refine ⟨hp1, fun u hu => ?_, fun v hv => ?_, hl2⟩
      · cases isLeft
        · exact hl1L u (by simp) hu
        · simp only [↓reduceIte] at hgt
          by_cases h' : u.val = xV
          · rw [h'] at hu; omega
          · exact hl1L u (fun _ => h') hu
      · cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at hgt
          by_cases h' : v.val = xV
          · rw [h'] at hv; omega
          · exact hl1R v (fun _ => h') hv
        · exact hl1R v (by simp) hv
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
        dsimp only [x4, Data.set_mem]; rw [hm3]; omega⟩
    cases isLeft <;> exact e1.seq (e2.seq (e3.seq (e4.seq (e5.branch_neg hnc_gt))))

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
  have hfit := edcs_fit_all hw
  have hsum_fit : Fits w (x.mem (base + sOvLLen) + x.mem (base + sOvRLen) +
      x.mem (base + sScLLen) + x.mem (base + sScRLen)) := by
    have h1 := hs.ovLLen_le
    have h2 := hs.ovRLen_le; have h3 := hs.scLLen_le; have h4 := hs.scRLen_le
    dsimp only [sOvLLen, sOvRLen, sScLLen, sScRLen] at h1 h2 h3 h4
    exact hw.of_le (by edcs_addr)
  obtain ⟨x1, e1, m1, b1, rv1,
    rr1⟩ := exec_loadHdr_step (w := w) (base := base) (slot := sOvLLen) (dst :=
      rWork) (by decide) hb (hfit.1 _ (by decide))
  obtain ⟨x2, e2, m2, b2, rv2,
    rr2⟩ := exec_loadHdr_step (w := w) (base := base) (slot := sOvRLen) (dst :=
      rVal) (by decide) b1 (hfit.1 _ (by decide))
  rw [m1] at rv2
  have e3 : ExecWithin w (ram[ rWork ← rWork + rVal ] : Code .standard 48) x2
      (x2.set rWork (x.mem (base + sOvLLen) + x.mem (base + sOvRLen))) 1 := by
    refine WP.execWithin ?_
    have hrw : x2.regs rWork = x.mem (base + sOvLLen) :=
      (rr2 rWork (by decide) (by decide)).trans rv1
    have hf : Fits w (x.mem (base + sOvLLen) + x.mem (base + sOvRLen)) := hsum_fit.of_le (by omega)
    wram_exec [hrw, rv2, hf]; rfl
  let x3 := x2.set rWork (x.mem (base + sOvLLen) + x.mem (base + sOvRLen))
  obtain ⟨x4, e4, m4, b4, rv4,
    rr4⟩ := exec_loadHdr_step (w := w) (base := base) (slot := sScLLen) (dst := rVal) (x :=
      x3) (by decide) (by wram_simp [x3, b2]) (hfit.1 _ (by decide))
  rw [show x3.mem = x.mem from m2.trans m1] at rv4
  have e5 : ExecWithin w (ram[ rWork ← rWork + rVal ] : Code .standard 48) x4
      (x4.set rWork (x.mem (base + sOvLLen) + x.mem (base + sOvRLen) + x.mem (base + sScLLen))) 1 :=
        by
    refine WP.execWithin ?_
    have hrw : x4.regs rWork = x.mem (base + sOvLLen) + x.mem (base + sOvRLen) :=
      (rr4 rWork (by decide) (by decide)).trans (by wram_simp [x3])
    have hf : Fits w (x.mem (base + sOvLLen) + x.mem (base + sOvRLen) + x.mem (base + sScLLen)) :=
      hsum_fit.of_le (by omega)
    wram_exec [hrw, rv4, hf]; rfl
  let x5 := x4.set rWork (x.mem (base + sOvLLen) + x.mem (base + sOvRLen) + x.mem (base + sScLLen))
  obtain ⟨x6, e6, m6, b6, rv6,
    rr6⟩ := exec_loadHdr_step (w := w) (base := base) (slot := sScRLen) (dst := rVal) (x :=
      x5) (by decide) (by wram_simp [x5, b4]) (hfit.1 _ (by decide))
  rw [show x5.mem = x.mem from m4.trans (m2.trans m1)] at rv6
  have e7 : ExecWithin w (ram[ rWork ← rWork + rVal ] : Code .standard 48) x6
      (x6.set rWork (x.mem (base + sOvLLen) + x.mem (base + sOvRLen) + x.mem (base + sScLLen)
        + x.mem (base + sScRLen))) 1 := by
    refine WP.execWithin ?_
    have hrw : x6.regs rWork = x.mem (base + sOvLLen) + x.mem (base + sOvRLen)
      + x.mem (base + sScLLen) :=
      (rr6 rWork (by decide) (by decide)).trans (by wram_simp [x5])
    wram_exec [hrw, rv6, hsum_fit]; rfl
  refine ⟨_, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7)))))).mono (by omega),
    m6.trans (m4.trans (m2.trans m1)), by wram_simp [b6], by wram_simp, fun i h1' h2' h3' => by
      simp only [Data.set, Function.update_of_ne h3']; rw [rr6 i h1' h2']
      dsimp only [x5]; simp only [Data.set, Function.update_of_ne h3']; rw [rr4 i h1' h2']
      dsimp only [x3]; simp only [Data.set, Function.update_of_ne h3']
      exact (rr2 i h1' h2').trans (rr1 i h1' h3')⟩

private theorem exec_maintainLoop {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base)) :
    ∀ Φ (x : Data 48), memPotMaint P base x.mem ≤ Φ →
      x.regs rBase = base → x.regs rZero = 0 → x.regs rOne = 1 →
      x.regs rBeta = P.beta → x.regs rBetaScan = P.betaScan → x.regs rGamma = P.gamma →
      x.regs rWork = x.mem (base + sOvLLen) + x.mem (base + sOvRLen) +
        x.mem (base + sScLLen) + x.mem (base + sScRLen) →
      HdrInv P base x.mem → PoolInv P base x.mem → SubgraphInv P base x.mem →
      EDCSMaintInv P base x.mem →
      ∃ y T, ExecWithin w (.loop (.lt rZero rWork) maintainBody) x y T ∧
        y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
        MaintFrame P base x.mem y.mem ∧ SubgraphInv P base y.mem ∧ EDCSMaintInv P base y.mem ∧
        y.mem (base + sOvLLen) = 0 ∧ y.mem (base + sOvRLen) = 0 ∧
        y.mem (base + sScLLen) = 0 ∧ y.mem (base + sScRLen) = 0 ∧
        T + memPotMaint P base y.mem ≤ memPotMaint P base x.mem + 2 := by
  have hfit := edcs_fit_all hw
  intro Φ; induction Φ using Nat.strong_induction_on with
  | ind Φ ih =>
    intro x hΦ hb h0 h1 hbt hbs hg hwk hhdr hp hs hm
    by_cases hpos : 0 < x.regs rWork
    · have hc_loop : (Cond.lt rZero rWork).Holds x := by rw [Cond.holds_lt, h0]; exact hpos
      obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadHdr_step (w := w) (base := base)
        (slot := sOvLLen) (dst := rVal) (by decide) hb (hfit.1 _ (by decide))
      have h0_1 : x1.regs rZero = 0 := (rr1 rZero (by decide) (by decide)).trans h0
      have hdisp : ∃ x2 T2, ExecWithin w
          (.branch (.lt rZero rVal) (overfullScanSideCode true)
            (.seq (loadHdr rVal sOvRLen)
              (.branch (.lt rZero rVal) (overfullScanSideCode false)
                (.seq (loadHdr rVal sScLLen)
                  (.branch (.lt rZero rVal) (scanGEdgesSideCode true)
                    (scanGEdgesSideCode false)))))) x1 x2 T2 ∧
          x2.regs rBase = base ∧ x2.regs rZero = 0 ∧ x2.regs rOne = 1 ∧
          x2.regs rBeta = P.beta ∧ x2.regs rBetaScan = P.betaScan ∧ x2.regs rGamma = P.gamma ∧
          MaintFrame P base x.mem x2.mem ∧ SubgraphInv P base x2.mem ∧ EDCSMaintInv P base x2.mem ∧
          T2 + 20 + memPotMaint P base x2.mem ≤ memPotMaint P base x.mem := by
        by_cases h1p : 0 < x.mem (base + sOvLLen)
        · have hc : (Cond.lt rZero rVal).Holds x1 := by rw [Cond.holds_lt, h0_1, rv1]; exact h1p
          obtain ⟨x2, T2, e2, b2, h02, h12, hbt2, hbs2, hg2, hmf2, hs2, hm2, hpot2⟩ :=
            exec_overfullScanSideCode (isLeft := true) hw b1 h0_1
              ((rr1 rOne (by decide) (by decide)).trans h1) ((rr1 rBeta
                (by decide) (by decide)).trans hbt)
              ((rr1 rBetaScan (by decide) (by decide)).trans hbs) ((rr1 rGamma
                (by decide) (by decide)).trans hg)
              (m1 ▸ hhdr) (m1 ▸ hp) (m1 ▸ hs) (m1 ▸ hm) (m1 ▸ h1p)
          rw [m1] at hmf2 hpot2
          exact ⟨x2, T2 + 1, e2.branch_pos hc, b2, h02, h12, hbt2, hbs2, hg2, hmf2, hs2, hm2,
            by omega⟩
        · have hnc : ¬(Cond.lt rZero rVal).Holds x1 := by rw [Cond.holds_lt, h0_1, rv1]; exact h1p
          obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadHdr_step (w := w) (base := base)
            (slot := sOvRLen) (dst := rVal) (x := x1) (by decide) b1 (hfit.1 _ (by decide))
          rw [m1] at rv2; have hm2 : x2.mem = x.mem := m2.trans m1
          have h0_2 : x2.regs rZero = 0 := (rr2 rZero (by decide) (by decide)).trans h0_1
          by_cases h2p : 0 < x.mem (base + sOvRLen)
          · have hc2 : (Cond.lt rZero rVal).Holds x2 := by rw [Cond.holds_lt, h0_2, rv2]; exact h2p
            obtain ⟨x3, T3, e3, b3, h03, h13, hbt3, hbs3, hg3, hmf3, hs3, hm3, hpot3⟩ :=
              exec_overfullScanSideCode (isLeft := false) hw b2 h0_2
                ((rr2 rOne (by decide) (by decide)).trans ((rr1 rOne
                  (by decide) (by decide)).trans h1))
                ((rr2 rBeta (by decide) (by decide)).trans ((rr1 rBeta
                  (by decide) (by decide)).trans hbt))
                ((rr2 rBetaScan (by decide) (by decide)).trans ((rr1 rBetaScan
                  (by decide) (by decide)).trans hbs))
                ((rr2 rGamma (by decide) (by decide)).trans ((rr1 rGamma
                  (by decide) (by decide)).trans hg))
                (hm2 ▸ hhdr) (hm2 ▸ hp) (hm2 ▸ hs) (hm2 ▸ hm) (hm2 ▸ h2p)
            rw [hm2] at hmf3 hpot3
            exact ⟨x3, 3 + (T3 + 1) + 2, (e2.seq (e3.branch_pos hc2)).branch_neg hnc,
              b3, h03, h13, hbt3, hbs3, hg3, hmf3, hs3, hm3, by omega⟩
          · have hnc2 : ¬(Cond.lt rZero rVal).Holds x2 := by
              rw [Cond.holds_lt, h0_2, rv2]; exact h2p
            obtain ⟨x3, e3, m3, b3, rv3, rr3⟩ := exec_loadHdr_step (w := w) (base := base)
              (slot := sScLLen) (dst := rVal) (x := x2) (by decide) b2 (hfit.1 _ (by decide))
            rw [hm2] at rv3; have hm3 : x3.mem = x.mem := m3.trans hm2
            have h0_3 : x3.regs rZero = 0 := (rr3 rZero (by decide) (by decide)).trans h0_2
            have h1_3 : x3.regs rOne = 1 :=
              (rr3 rOne (by decide) (by decide)).trans ((rr2 rOne
                (by decide) (by decide)).trans ((rr1 rOne (by decide) (by decide)).trans h1))
            have hbt_3 : x3.regs rBeta = P.beta :=
              (rr3 rBeta (by decide) (by decide)).trans ((rr2 rBeta
                (by decide) (by decide)).trans ((rr1 rBeta (by decide) (by decide)).trans hbt))
            have hbs_3 : x3.regs rBetaScan = P.betaScan :=
              (rr3 rBetaScan (by decide) (by decide)).trans ((rr2 rBetaScan
                (by decide) (by decide)).trans ((rr1 rBetaScan (by decide) (by decide)).trans hbs))
            have hg_3 : x3.regs rGamma = P.gamma :=
              (rr3 rGamma (by decide) (by decide)).trans ((rr2 rGamma
                (by decide) (by decide)).trans ((rr1 rGamma (by decide) (by decide)).trans hg))
            by_cases h3p : 0 < x.mem (base + sScLLen)
            · have hc3 : (Cond.lt rZero rVal).Holds x3 := by
                rw [Cond.holds_lt, h0_3, rv3]; exact h3p
              obtain ⟨x4, T4, e4, b4, h04, h14, hbt4, hbs4, hg4, hmf4, hs4, hm4, hpot4⟩ :=
                exec_scanGEdgesSideCode (isLeft := true) hw b3 h0_3 h1_3 hbt_3 hbs_3 hg_3
                  (hm3 ▸ hhdr) (hm3 ▸ hp) (hm3 ▸ hs) (hm3 ▸ hm) (hm3 ▸ h3p)
              rw [hm3] at hmf4 hpot4
              exact ⟨x4, 3 + (3 + (T4 + 1) + 2) + 2,
                (e2.seq ((e3.seq (e4.branch_pos hc3)).branch_neg hnc2)).branch_neg hnc,
                b4, h04, h14, hbt4, hbs4, hg4, hmf4, hs4, hm4, by omega⟩
            · have hnc3 : ¬(Cond.lt rZero rVal).Holds x3 := by
                rw [Cond.holds_lt, h0_3, rv3]; exact h3p
              have h4p : 0 < x.mem (base + sScRLen) := by omega
              obtain ⟨x4, T4, e4, b4, h04, h14, hbt4, hbs4, hg4, hmf4, hs4, hm4, hpot4⟩ :=
                exec_scanGEdgesSideCode (isLeft := false) hw b3 h0_3 h1_3 hbt_3 hbs_3 hg_3
                  (hm3 ▸ hhdr) (hm3 ▸ hp) (hm3 ▸ hs) (hm3 ▸ hm) (hm3 ▸ h4p)
              rw [hm3] at hmf4 hpot4
              exact ⟨x4, 3 + (3 + (T4 + 2) + 2) + 2,
                (e2.seq ((e3.seq (e4.branch_neg hnc3)).branch_neg hnc2)).branch_neg hnc,
                b4, h04, h14, hbt4, hbs4, hg4, hmf4, hs4, hm4, by omega⟩
      obtain ⟨x2, T2, e2, b2, h02, h12, hbt2, hbs2, hg2, hmf2, hs2, hm2, hpot2⟩ := hdisp
      obtain ⟨x3, e3, m3, b3, hwk3, rr3⟩ := exec_calcWorkCode hw b2 hs2
      have hlt_pot : memPotMaint P base x3.mem < Φ := by rw [m3]; omega
      obtain ⟨y, T, he_rest, by_, h0y, h1y, hmfy, hsy, hmy, he1, he2, he3, he4, hpoty⟩ :=
        ih (memPotMaint P base x3.mem) hlt_pot x3 (le_refl _) b3
          ((rr3 rZero (by decide) (by decide) (by decide)).trans h02)
          ((rr3 rOne (by decide) (by decide) (by decide)).trans h12)
          ((rr3 rBeta (by decide) (by decide) (by decide)).trans hbt2)
          ((rr3 rBetaScan (by decide) (by decide) (by decide)).trans hbs2)
          ((rr3 rGamma (by decide) (by decide) (by decide)).trans hg2) (by rw [m3]; exact hwk3)
          (m3 ▸ hmf2.hdr hhdr) (m3 ▸ hmf2.pool hp) (m3 ▸ hs2) (m3 ▸ hm2)
      rw [m3] at hmfy hpoty
      exact ⟨y, (3 + (T2 + 15)) + T + 2, ExecWithin.loop_iter hc_loop (e1.seq (e2.seq e3)) he_rest,
        by_, h0y, h1y, hmf2.trans hmfy, hsy, hmy, he1, he2, he3, he4, by omega⟩
    · have hnc : ¬(Cond.lt rZero rWork).Holds x := by rw [Cond.holds_lt, h0]; exact hpos
      exact ⟨x, 2, ExecWithin.loop_exit hnc, hb, h0, h1, MaintFrame.refl, hs, hm,
        by omega, by omega, by omega, by omega, by omega⟩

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
  have hfit := edcs_fit_all hw
  obtain ⟨x1, e1, m1, b1, rv1,
    rr1⟩ := exec_loadHdr_step (w := w) (base := base) (slot := sBeta) (dst :=
      rBeta) (by decide) hb (hfit.1 _ (by decide))
  rw [hhdr.hBeta] at rv1
  obtain ⟨x2, e2, m2, b2, rv2,
    rr2⟩ := exec_loadHdr_step (w := w) (base := base) (slot := sBetaScan) (dst :=
      rBetaScan) (by decide) b1 (hfit.1 _ (by decide))
  rw [m1, hhdr.hBetaScan] at rv2
  obtain ⟨x3, e3, m3, b3, rv3,
    rr3⟩ := exec_loadHdr_step (w := w) (base := base) (slot := sGamma) (dst :=
      rGamma) (by decide) b2 (hfit.1 _ (by decide))
  rw [m2, m1, hhdr.hGamma] at rv3
  have hm3 : x3.mem = x.mem := m3.trans (m2.trans m1)
  obtain ⟨x4, e4, m4, b4, hwk4, rr4⟩ := exec_calcWorkCode hw b3 (hm3 ▸ hs)
  have hm4 : x4.mem = x.mem := m4.trans hm3
  obtain ⟨y, T, e5, by_, h0y, h1y, hmfy, hsy, hmy, he1, he2, he3, he4, hpoty⟩ :=
    exec_maintainLoop hw (memPotMaint P base x.mem) x4 (by rw [hm4]) b4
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
      ((rr4 rGamma (by decide) (by decide) (by decide)).trans rv3) (by rw [m4]; exact hwk4)
      (hm4 ▸ hhdr) (hm4 ▸ hp) (hm4 ▸ hs) (hm4 ▸ hm)
  rw [hm4] at hmfy hpoty
  exact ⟨y, 3 + (3 + (3 + (15 + T))), e1.seq (e2.seq (e3.seq (e4.seq e5))),
    by_, h0y, h1y, hmfy, hsy, hmy, he1, he2, he3, he4, by omega⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
