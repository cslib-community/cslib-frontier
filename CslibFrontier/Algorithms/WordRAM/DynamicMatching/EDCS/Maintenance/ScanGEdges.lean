/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Invariants
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance.EdgeUpdate
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance.ScanStack

import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance.AdjH
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Ring

/-!
# Lazy Incident-List Scans for Dynamic EDCS Maintenance

This module implements and verifies `scanGEdgesSideCode`, which pops a vertex from `scStackL` or
`scStackR` and, whenever `scanDeg[v] - degH[v] > P.gamma`, resets `scanDeg[v] := degH[v]` and
walks the vertex's `G`-adjacency doubly-linked list, inserting any underfull non-`H` edge
(`degH(u) + degH(v) < P.betaScan`) via `addToHCode` while restoring `EDCSMaintInv` and charging
the scan cost against `memPotMaint`.

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.scanGEdgesSideCode`: pops one vertex from
  `scStackL` or `scStackR` and performs a lazy incident-list scan if `scanDeg - degH > gamma`.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_scanGEdgesSideCode`: execution, frame,
  invariant restoration, and potential-drop certificate for `scanGEdgesSideCode`.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM

attribute [local wram_arith] Params.space Params.wordBound
  sBeta sBetaScan sGamma sBump sFreeTop sNumG sNumH
  sActLCnt sActRCnt sOvLLen sOvRLen sScLLen sScRLen
  pUEnd pVEnd pInH pNextL pNextR pPosHL pPosHR
  pHeadL pDegHL pScanDegL pActL pActLPos pOvStackL pInOvL pScStackL pInScL
  pHeadR pDegHR pScanDegR pActR pActRPos pOvStackR pInOvR pScStackR pInScR pAdjHL pAdjHR
  aUEnd aVEnd aAlive aInH aPrevL aNextL aPrevR aNextR aFreeStack aPosHL aPosHR aInM aLeftBase
  aHeadL aDegHL aScanDegL aActL aActLPos aMatchL aOvStackL aInOvL aScStackL aInScL aRightBase
  aHeadR aDegHR aScanDegR aActR aActRPos aMatchR aOvStackR aInOvR aScStackR aInScR
  aAdjHL aAdjHR aHK MaintMod

private theorem cSc_mul_gamma_succ_ge (P : Params) :
    P.cScFull + 80 ≤ P.cSc * (P.gamma + 1) := by
  unfold Params.cSc
  have hlt := Nat.lt_div_mul_add (a := P.cScFull + 80 + P.gamma) (b := P.gamma + 1) (by omega)
  have hr : ((P.cScFull + 80 + P.gamma) / (P.gamma + 1) + 1) * (P.gamma + 1) =
      (P.cScFull + 80 + P.gamma) / (P.gamma + 1) * (P.gamma + 1) + (P.gamma + 1) := by ring
  omega

/-- Conditional edge-addition block inside `scanGEdgesBody`. -/
private def scanEdgeAddCode : Code .standard 48 :=
  .branch (.eq rVal rZero)
    (.seq (loadArr rU pUEnd rH)
      (.seq (loadArr rV pVEnd rH)
        (.seq (loadArr rVal pDegHL rU)
          (.seq (loadArr rVal2 pDegHR rV)
            (.seq (ram[ rVal ← rVal + rVal2 ])
              (.branch (.lt rVal rBetaScan) addToHCode (ram[ rVal ← rVal ])))))))
    (ram[ rVal ← rVal ])

/-- Inner loop body of `scanGEdgesSideCode`: walks `DLChain` via `nextPtr` and adds underfull edges
to `H`. -/
private def scanGEdgesBody (nextPtr : ℕ) : Code .standard 48 :=
  .seq (ram[ rH ← rEdge - rOne ])
    (.seq (loadArr rNext nextPtr rH)
      (.seq (loadArr rVal pInH rH) (.seq scanEdgeAddCode (ram[ rEdge ← rNext ]))))

/-- Pop one vertex from `scStackL/R`; if `scanDeg - degH > γ`, reset `scanDeg := degH` and scan its
`G`-list. -/
def scanGEdgesSideCode (isLeft : Bool) : Code .standard 48 :=
  let (scanPtr, degPtr, headPtr, nextPtr) :=
    if isLeft then (pScanDegL, pDegHL, pHeadL, pNextL)
    else (pScanDegR, pDegHR, pHeadR, pNextR)
  .seq (popWorkStackCode false isLeft)
    (.seq (loadArr rVal scanPtr rTmp2)
      (.seq (loadArr rVal2 degPtr rTmp2)
        (.seq (ram[ rVal ← rVal - rVal2 ])
          (.branch (.lt rGamma rVal)
            (.seq (storeArr scanPtr rTmp2 rVal2)
              (.seq (loadArr rEdge headPtr rTmp2)
                (.loop (.lt rZero rEdge) (scanGEdgesBody nextPtr))))
            (ram[ rVal ← rVal ])))))

private structure ScanLoopInv (P : Params) (base : ℕ) (suf : List ℕ) (mem : ℕ → ℕ) : Prop where
  p1 : ∀ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 1 → mem (aInH P base + h.val) = 1 →
    P.beta < mem (aDegHL P base + mem (aUEnd P base + h.val)) +
      mem (aDegHR P base + mem (aVEnd P base + h.val)) →
    mem (aInOvL P base + mem (aUEnd P base + h.val)) = 1 ∨
      mem (aInOvR P base + mem (aVEnd P base + h.val)) = 1
  l1L : ∀ u : Fin P.nL, P.gamma < mem (aScanDegL P base + u.val) - mem (aDegHL P base + u.val) →
    mem (aInScL P base + u.val) = 1
  l1R : ∀ v : Fin P.nR, P.gamma < mem (aScanDegR P base + v.val) - mem (aDegHR P base + v.val) →
    mem (aInScR P base + v.val) = 1
  l2 : ∀ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 1 → mem (aInH P base + h.val) = 0 →
    h.val ∉ suf →
    P.betaScan ≤ mem (aScanDegL P base + mem (aUEnd P base + h.val)) +
      mem (aScanDegR P base + mem (aVEnd P base + h.val))

private structure LoadArrPtrRes (w base ptrSlot arrBase idxVal : ℕ) (dst idx : Fin 48)
    (s s' : Data 48) : Prop where
  exec : ExecWithin w (loadArr dst ptrSlot idx) s s' 5
  mem : s'.mem = s.mem
  base_eq : s'.regs rBase = base
  val_eq : s'.regs dst = s.mem (arrBase + idxVal)
  regs : ∀ i : Fin 48, i ≠ rPtr → i ≠ dst → s'.regs i = s.regs i

private theorem exec_loadArr_of_ptr {P : Params} {w base idxVal : ℕ}
    (ptrSlot arrBase : ℕ) (dst idx : Fin 48) (s : Data 48) (hw : Fits w (P.wordBound base))
    (hdstB : dst ≠ rBase) (hidxP : idx ≠ rPtr) (hb : s.regs rBase = base)
    (hi : s.regs idx = idxVal) (hslot : ptrSlot < 64)
    (hptr : s.mem (base + ptrSlot) = arrBase) (hfit : Fits w (arrBase + idxVal)) :
    ∃ s', LoadArrPtrRes w base ptrSlot arrBase idxVal dst idx s s' := by
  obtain ⟨s', es, ms, hrest⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := ptrSlot) (idxVal := idxVal) (dst := dst) (idx := idx) (x := s)
    hdstB hidxP hb hi (fits_hdr hw hslot) (hptr.symm ▸ hfit)
  obtain ⟨bs, rvs, rrs⟩ := hrest
  exact ⟨s', ⟨es, ms, bs, hptr ▸ rvs, rrs⟩⟩

private structure AddToHRes (P : Params) (w base h u v : ℕ) (xm : ℕ → ℕ)
    (x y : Data 48) : Prop where
  exec : ExecWithin w addToHCode x y 200
  regs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i
  frame : MaintFrame P base xm y.mem
  sub : SubgraphInv P base y.mem
  inH1 : y.mem (aInH P base + h) = 1
  inHOth : ∀ k < P.maxEdges, k ≠ h → y.mem (aInH P base + k) = xm (aInH P base + k)
  dLOth : ∀ u' < P.nL, u' ≠ u → y.mem (aDegHL P base + u') = xm (aDegHL P base + u')
  dROth : ∀ v' < P.nR, v' ≠ v → y.mem (aDegHR P base + v') = xm (aDegHR P base + v')
  scL : ∀ u' < P.nL, xm (aScanDegL P base + u') ≤ y.mem (aScanDegL P base + u') ∧
    y.mem (aScanDegL P base + u') - y.mem (aDegHL P base + u') ≤
      xm (aScanDegL P base + u') - xm (aDegHL P base + u')
  scR : ∀ v' < P.nR, xm (aScanDegR P base + v') ≤ y.mem (aScanDegR P base + v') ∧
    y.mem (aScanDegR P base + v') - y.mem (aDegHR P base + v') ≤
      xm (aScanDegR P base + v') - xm (aDegHR P base + v')
  ovLu : y.mem (aInOvL P base + u) = 1
  ovRv : y.mem (aInOvR P base + v) = 1
  ovLm : ∀ u' < P.nL, xm (aInOvL P base + u') = 1 → y.mem (aInOvL P base + u') = 1
  ovRm : ∀ v' < P.nR, xm (aInOvR P base + v') = 1 → y.mem (aInOvR P base + v') = 1
  scLm : ∀ u' < P.nL, y.mem (aInScL P base + u') = xm (aInScL P base + u')
  scRm : ∀ v' < P.nR, y.mem (aInScR P base + v') = xm (aInScR P base + v')
  pot_drop : xm (aDegHL P base + u) + xm (aDegHR P base + v) < P.betaScan →
    320 + memPotMaint P base y.mem ≤ memPotMaint P base xm

private theorem addToH_res {P : Params} {w base h u v : ℕ} {xm : ℕ → ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48} (hxm : x.mem = xm)
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hh_reg : x.regs rH = h) (hu_reg : x.regs rU = u) (hv_reg : x.regs rV = v)
    (hbs_reg : x.regs rBetaScan = P.betaScan)
    (hhdr : HdrInv P base xm) (hp : PoolInv P base xm) (hs : SubgraphInv P base xm)
    (hh_lt : h < P.maxEdges) (hal : xm (aAlive P base + h) = 1)
    (hin0 : xm (aInH P base + h) = 0)
    (hu_eq : xm (aUEnd P base + h) = u) (hv_eq : xm (aVEnd P base + h) = v)
    (hdu_lt : xm (aDegHL P base + u) < P.betaScan)
    (hdv_lt : xm (aDegHR P base + v) < P.betaScan) :
    ∃ y : Data 48, AddToHRes P w base h u v xm x y := by
  obtain ⟨y, e, -, rr, r1⟩ := exec_addToHCode hw hb h0 h1 hh_reg hu_reg hv_reg hbs_reg
    (hxm ▸ hhdr) (hxm ▸ hp) (hxm ▸ hs) hh_lt (hxm ▸ hal) (hxm ▸ hin0)
    (hxm ▸ hu_eq) (hxm ▸ hv_eq) (hxm ▸ hdu_lt) (hxm ▸ hdv_lt)
  obtain ⟨hmf, hsy, hin1, hinOth, r2⟩ := r1
  obtain ⟨-, -, hdLO, hdRO, r3⟩ := r2
  obtain ⟨hscL, hscR, hovLu, hovRv, r4⟩ := r3
  obtain ⟨hovLm, hovRm, hscLm, hscRm, hpot⟩ := r4
  rw [hxm] at hmf hinOth hdLO hdRO hscL hscR hovLm hovRm hscLm hscRm hpot
  exact ⟨y, ⟨e, rr, hmf, hsy, hin1, hinOth, hdLO, hdRO, hscL, hscR, hovLu, hovRv, hovLm, hovRm,
    hscLm, hscRm, hpot⟩⟩

private theorem poolInv_listSide (isLeft : Bool) {P : Params} {base xV : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (hv : xV < if isLeft then P.nL else P.nR) :
    ∃ xs : List ℕ,
      DLChain (mem ((if isLeft then aHeadL P base else aHeadR P base) + xV))
        (fun k => mem ((if isLeft then aPrevL P base else aPrevR P base) + k))
        (fun k => mem ((if isLeft then aNextL P base else aNextR P base) + k)) xs ∧
      (∀ k, k ∈ xs ↔ ∃ h : Fin P.maxEdges, h.val = k ∧ mem (aAlive P base + h.val) = 1 ∧
        mem ((if isLeft then aUEnd P base else aVEnd P base) + h.val) = xV) ∧
      xs.length ≤ P.maxSide := by
  let A (h : Fin P.maxEdges) := mem (aAlive P base + h.val) = 1
  have go (bO bS : ℕ) {c hd : ℕ} {pr nx : ℕ → ℕ} {xs : List ℕ} (hc : c ≤ P.maxSide)
      (hch : DLChain hd pr nx xs) (hm : ∀ k, k ∈ xs ↔ ∃ h, h.val = k ∧ A h ∧ mem (bS + h.val) = xV)
      (hl : ∀ h, A h → mem (bO + h.val) < c) (hi : ∀ a b, A a → A b →
        mem (bS + a.val) = mem (bS + b.val) → mem (bO + a.val) = mem (bO + b.val) → a = b) :=
    (hch.length_le_of_inj (f := fun k => mem (bO + k))
      (fun k hk => ((hm k).mp hk).elim fun h ⟨e, a, _⟩ => e ▸ hl h a) fun a ha b hb he =>
      ((hm a).mp ha).elim fun a' ⟨e1, a1, s1⟩ => ((hm b).mp hb).elim fun b' ⟨e2, a2, s2⟩ =>
      e1 ▸ e2 ▸ congrArg Fin.val (hi a' b' a1 a2 (s1.trans s2.symm) (e1 ▸ e2 ▸ he))).trans hc
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
  · exact (hp.listR ⟨xV, hv⟩).elim fun _ ⟨h, m⟩ => ⟨_, h, m, go (aUEnd P base) (aVEnd P base)
      (le_max_left _ _) h m (fun _ a => (hp.ends_lt _ a).1) fun _ _ u v => flip (hp.simple _ _ u v)⟩
  · exact (hp.listL ⟨xV, hv⟩).elim fun _ ⟨h, m⟩ => ⟨_, h, m, go (aVEnd P base) (aUEnd P base)
      (le_max_right _ _) h m (fun _ a => (hp.ends_lt _ a).2) hp.simple⟩

private theorem exec_scanGEdgesLoop {isLeft : Bool} {P : Params} {w base : ℕ}
    (hw : Fits w (P.wordBound base)) (suf₀ : List ℕ) {x₀ : Data 48}
    (hnd₀ : suf₀.Nodup)
    (hmem₀ : ∀ h ∈ suf₀, h < P.maxEdges ∧ x₀.mem (aAlive P base + h) = 1)
    (hedge₀ : x₀.regs rEdge = optSucc suf₀.head?)
    (hnext₀ : ∀ i (hi : i < suf₀.length),
      x₀.mem ((if isLeft then aNextL P base else aNextR P base) + suf₀[i]) =
        optSucc suf₀[i + 1]?)
    (hregs₀ : MaintRegs P base x₀)
    (hhdr₀ : HdrInv P base x₀.mem) (hp₀ : PoolInv P base x₀.mem) (hs₀ : SubgraphInv P base x₀.mem)
    (hinv₀ : ScanLoopInv P base suf₀ x₀.mem) :
    ∃ y T, ExecWithin w
        (.loop (.lt rZero rEdge) (scanGEdgesBody (if isLeft then pNextL else pNextR))) x₀ y T ∧
      MaintRegs P base y ∧ MaintFrame P base x₀.mem y.mem ∧ SubgraphInv P base y.mem ∧
      EDCSMaintInv P base y.mem ∧
      T + memPotMaint P base y.mem ≤ 40 * suf₀.length + 2 + memPotMaint P base x₀.mem := by
  have hfk := fits_aHK hw
  let I : Data 48 → Prop := fun s =>
    ∃ k ≤ suf₀.length, s.regs rEdge = optSucc (suf₀.drop k).head? ∧ MaintRegs P base s ∧
      MaintFrame P base x₀.mem s.mem ∧ SubgraphInv P base s.mem ∧
      ScanLoopInv P base (suf₀.drop k) s.mem
  let Φ : Data 48 → ℕ := fun s =>
    40 * (if s.regs rEdge = 0 then 0 else suf₀.length - suf₀.idxOf (s.regs rEdge - 1)) +
      memPotMaint P base s.mem
  have hΦ_eq : ∀ s k (hk : k ≤ suf₀.length), s.regs rEdge = optSucc (suf₀.drop k).head? →
      Φ s = 40 * (suf₀.length - k) + memPotMaint P base s.mem := fun s k hk he => by
    dsimp only [Φ]
    by_cases hlt : k < suf₀.length
    · rw [List.drop_eq_getElem_cons hlt, List.head?_cons, optSucc] at he
      simp only [show s.regs rEdge ≠ 0 by omega, ↓reduceIte]
      rw [show s.regs rEdge - 1 = suf₀[k] by omega, hnd₀.idxOf_getElem k hlt]
    · obtain rfl : k = suf₀.length := by omega
      rw [List.drop_length, List.head?_nil, optSucc] at he
      simp only [he, ↓reduceIte, Nat.sub_self]
  have hdrop_zero : ∀ k ≤ suf₀.length, optSucc (suf₀.drop k).head? = 0 ↔ k = suf₀.length :=
    fun k hk => if hlt : k < suf₀.length then by
      rw [List.drop_eq_getElem_cons hlt, List.head?_cons, optSucc]
      omega
    else by
      obtain rfl : k = suf₀.length := by omega
      simp [optSucc]
  have hbody : ∀ x, I x → (Cond.lt rZero rEdge).Holds x →
      ∃ y T, ExecWithin w (scanGEdgesBody (if isLeft then pNextL else pNextR)) x y T ∧
        I y ∧ T + 2 + Φ y ≤ Φ x := by
    intro x ⟨k, hk_le, hedge, hregs, hrest⟩ hc_loop
    obtain ⟨hmf, hsub, hinv⟩ := hrest
    have hhdr := hmf.hdr hhdr₀
    have hp := hmf.pool hp₀
    rw [Cond.holds_lt, hregs.h0] at hc_loop
    have hk_lt : k < suf₀.length := lt_of_le_of_ne hk_le fun heq => by
      have := (hdrop_zero k hk_le).mpr heq
      omega
    set h := suf₀[k]
    set rest := suf₀.drop (k + 1)
    have hdrop : suf₀.drop k = h :: rest := List.drop_eq_getElem_cons hk_lt
    rw [hdrop] at hedge hinv
    have hh_lt : h < P.maxEdges := (hmem₀ h (List.getElem_mem hk_lt)).1
    have hal_h : x.mem (aAlive P base + h) = 1 :=
      (hmf _ (by wram_omega)).trans (hmem₀ h (List.getElem_mem hk_lt)).2
    have hnext_h : x.mem ((if isLeft then aNextL P base else aNextR P base) + h) =
        optSucc rest.head? := by
      rw [hmf _ (by cases isLeft <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> wram_omega), hnext₀ k hk_lt, List.head?_drop]
    let x1 := x.set rH h
    have e1 : ExecWithin w (ram[ rH ← rEdge - rOne ] : Code .standard 48) x x1 1 :=
      exec_subOne_step (w := w) (by simpa [optSucc] using hedge) hregs.h1 (by wram_omega)
    obtain ⟨x2, s2⟩ := exec_loadArr_of_ptr (idxVal := h)
      (if isLeft then pNextL else pNextR) (if isLeft then aNextL P base else aNextR P base)
      rNext rH x1 hw (by decide) (by decide) (by wram_simp [x1, hregs.hb]) (by wram_simp [x1])
      (by cases isLeft <;> decide)
      (by cases isLeft <;> exact hhdr.ptr_eq (by decide) (by decide) rfl)
      (by cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> wram_omega)
    obtain ⟨x3, s3⟩ := exec_loadArr_of_ptr (idxVal := h) pInH (aInH P base)
      rVal rH x2 hw (by decide) (by decide) s2.base_eq
      ((s2.regs rH (by decide) (by decide)).trans (by wram_simp [x1])) (by decide)
      (s2.mem ▸ hhdr.ptr_eq (by decide) (by decide) rfl) (by wram_omega)
    have rv3 : x3.regs rVal = x.mem (aInH P base + h) := s3.val_eq.trans (congrFun s2.mem _)
    have hm3 : x3.mem = x.mem := s3.mem.trans s2.mem
    have hr3 (i : Fin 48) (h1' : i ≠ rPtr := by decide) (h2' : i ≠ rVal := by decide)
        (h3' : i ≠ rH := by decide) (h4' : i ≠ rNext := by decide) : x3.regs i = x.regs i := by
      rw [s3.regs i h1' h2', s2.regs i h1' h4']
      wram_simp [x1, h3']
    have h0_3 : x3.regs rZero = 0 := (hr3 rZero).trans hregs.h0
    have hstep : ∃ x4 T4, ExecWithin w scanEdgeAddCode x3 x4 T4 ∧
        (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 →
          i ≠ rU → i ≠ rV → x4.regs i = x3.regs i) ∧
        MaintFrame P base x.mem x4.mem ∧ SubgraphInv P base x4.mem ∧
        ScanLoopInv P base rest x4.mem ∧
        T4 + memPotMaint P base x4.mem ≤ 26 + memPotMaint P base x.mem := by
      rcases hsub.inH_bool ⟨h, hh_lt⟩ with hin0 | hin1
      · dsimp only at hin0
        have hc_eq : (Cond.eq rVal rZero).Holds x3 := by rw [Cond.holds_eq, rv3, hin0, h0_3]
        set u := x.mem (aUEnd P base + h) with hu_def
        set v := x.mem (aVEnd P base + h) with hv_def
        obtain ⟨hu_lt, hv_lt⟩ := hp.ends_lt ⟨h, hh_lt⟩ hal_h
        have hh3 : x3.regs rH = h := (s3.regs rH (by decide) (by decide)).trans
          ((s2.regs rH (by decide) (by decide)).trans (by wram_simp [x1]))
        obtain ⟨x8, he_wrap, hm8', b8, hrest8⟩ := exec_loadDegSum_step hw
          (x := x3) s3.base_eq hh3 (hm3 ▸ hhdr) (hm3 ▸ hp) (hm3 ▸ hsub) hh_lt (hm3 ▸ hal_h)
        obtain ⟨hu8, hv8, hrVal8, hrr8⟩ := hrest8
        have hm8 : x8.mem = x.mem := hm8'.trans hm3
        rw [hm3] at hu8 hv8 hrVal8
        have hbs8 : x8.regs rBetaScan = P.betaScan :=
          (hrr8 rBetaScan (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hr3 rBetaScan).trans hregs.hbs)
        by_cases hlt : x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v) < P.betaScan
        · have hc_lt : (Cond.lt rVal rBetaScan).Holds x8 := by rwa [Cond.holds_lt, hbs8, hrVal8]
          obtain ⟨x9, s9⟩ := addToH_res hw hm8 (x := x8) b8
            ((hrr8 rZero (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_3)
            ((hrr8 rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hr3 rOne).trans hregs.h1))
            ((hrr8 rH (by decide) (by decide) (by decide) (by decide) (by decide)).trans hh3)
            hu8 hv8 hbs8 hhdr hp hsub hh_lt hal_h hin0 rfl rfl
            (lt_of_le_of_lt (Nat.le_add_right _ _) hlt) (lt_of_le_of_lt (Nat.le_add_left _ _) hlt)
          have hinv9 : ScanLoopInv P base rest x9.mem :=
            ⟨fun q hal_q hin_q hgt_q => by
              obtain ⟨hal_eq, hku, hkv⟩ := s9.frame.keep_edge q.isLt
              have hal_old := hal_eq.symm.trans hal_q
              rw [hku, hkv] at hgt_q ⊢
              by_cases hku_eq : x.mem (aUEnd P base + q.val) = u
              · exact Or.inl (hku_eq ▸ s9.ovLu)
              · by_cases hkv_eq : x.mem (aVEnd P base + q.val) = v
                · exact Or.inr (hkv_eq ▸ s9.ovRv)
                · have hkh : q.val ≠ h := fun heq => hku_eq (by rw [heq])
                  rw [s9.dLOth _ (hp.ends_lt q hal_old).1 hku_eq,
                    s9.dROth _ (hp.ends_lt q hal_old).2 hkv_eq] at hgt_q
                  exact (hinv.p1 q hal_old (s9.inHOth q.val q.isLt hkh ▸ hin_q) hgt_q).imp
                    (s9.ovLm _ (hp.ends_lt q hal_old).1) (s9.ovRm _ (hp.ends_lt q hal_old).2),
             fun u' hu' => s9.scLm u'.val u'.isLt ▸ hinv.l1L u'
               (lt_of_lt_of_le hu' (s9.scL u'.val u'.isLt).2),
             fun v' hv' => s9.scRm v'.val v'.isLt ▸ hinv.l1R v'
               (lt_of_lt_of_le hv' (s9.scR v'.val v'.isLt).2),
             fun q hal_q hin0_q hnot => by
              obtain ⟨hal_eq, hku, hkv⟩ := s9.frame.keep_edge q.isLt
              have hal_old := hal_eq.symm.trans hal_q
              have hkh : q.val ≠ h := fun heq => Nat.one_ne_zero (s9.inH1.symm.trans (heq ▸ hin0_q))
              exact hku ▸ hkv ▸ le_trans (hinv.l2 q hal_old (s9.inHOth q.val q.isLt hkh ▸ hin0_q)
                (by simp [hkh, hnot])) (Nat.add_le_add (s9.scL _ (hp.ends_lt q hal_old).1).1
                  (s9.scR _ (hp.ends_lt q hal_old).2).1)⟩
          have := s9.pot_drop hlt
          exact ⟨x9, 223, ((he_wrap (s9.exec.branch_pos hc_lt)).branch_pos hc_eq).mono (by omega),
            fun i h1' h2' h3' h4' h5' h6' =>
              (s9.regs i h1' h2' h3' h4').trans (hrr8 i h1' h2' h3' h5' h6'),
            s9.frame, s9.sub, hinv9, by omega⟩
        · have hnc_lt : ¬(Cond.lt rVal rBetaScan).Holds x8 := by
            rwa [Cond.holds_lt, hbs8, hrVal8]
          exact ⟨x8, 25,
            ((he_wrap ((exec_nop_step (w := w) rVal x8).branch_neg hnc_lt)).branch_pos hc_eq).mono
              (by omega),
            fun i h1' h2' h3' _ h5' h6' => hrr8 i h1' h2' h3' h5' h6',
            hm8.symm ▸ MaintFrame.refl, hm8 ▸ hsub,
            hm8 ▸ ⟨hinv.p1, hinv.l1L, hinv.l1R, fun q hal_q hin0_q hnot =>
              if hkh : q.val = h then hkh ▸ hu_def ▸ hv_def ▸ le_trans
                (show P.betaScan ≤ x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v) by omega)
                (Nat.add_le_add (hsub.scanDegL_ge ⟨u, hu_lt⟩) (hsub.scanDegR_ge ⟨v, hv_lt⟩))
              else hinv.l2 q hal_q hin0_q (by simp [hkh, hnot])⟩,
            hm8 ▸ by omega⟩
      · dsimp only at hin1
        have hnc_eq : ¬(Cond.eq rVal rZero).Holds x3 := by
          rw [Cond.holds_eq, rv3, hin1, h0_3]
          omega
        exact ⟨x3, 3, ((exec_nop_step (w := w) rVal x3).branch_neg hnc_eq).mono (by omega),
          fun _ _ _ _ _ _ _ => rfl, hm3.symm ▸ MaintFrame.refl, hm3 ▸ hsub,
          hm3 ▸ ⟨hinv.p1, hinv.l1L, hinv.l1R, fun q hal_q hin0_q hnot =>
            hinv.l2 q hal_q hin0_q (by
              simp only [List.mem_cons, not_or]
              exact ⟨fun heq => Nat.one_ne_zero (hin1.symm.trans (heq ▸ hin0_q)), hnot⟩)⟩,
          hm3 ▸ by omega⟩
    obtain ⟨x4, T4, e4, rr4, hrest4⟩ := hstep
    obtain ⟨hmf4, hsub4, hinv4, hpot4⟩ := hrest4
    let x5 := x4.set rEdge (optSucc rest.head?)
    have e5 : ExecWithin w (ram[ rEdge ← rNext ] : Code .standard 48) x4 x5 1 :=
      WP.execWithin (by
        wram_exec [(rr4 rNext (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans ((s3.regs _ (by decide) (by decide)).trans (s2.val_eq.trans hnext_h))]
        rfl)
    have hr5 (i : Fin 48) (h1' : i ≠ rPtr := by decide) (h2' : i ≠ rVal := by decide)
        (h3' : i ≠ rVal2 := by decide) (h4' : i ≠ rVal3 := by decide) (h5' : i ≠ rU := by decide)
        (h6' : i ≠ rV := by decide) (h7' : i ≠ rH := by decide) (h8' : i ≠ rNext := by decide)
        (h9' : i ≠ rEdge := by decide) : x5.regs i = x.regs i :=
      (show x5.regs i = x4.regs i by wram_simp [x5, h9']).trans
        ((rr4 i h1' h2' h3' h4' h5' h6').trans (hr3 i h1' h2' h7' h8'))
    have hedge5 : x5.regs rEdge = optSucc (suf₀.drop (k + 1)).head? := by wram_simp [x5, rest]
    have hΦx := hΦ_eq x k hk_le (hdrop.symm ▸ hedge)
    have hΦ5 := hΦ_eq x5 (k + 1) hk_lt hedge5
    exact ⟨x5, 12 + T4, (e1.seq (s2.exec.seq (s3.exec.seq (e4.seq e5)))).mono (by omega),
      ⟨k + 1, hk_lt, hedge5,
       hregs.of_eq ((hr5 rBase).trans hregs.hb) fun i hi =>
         by rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact hr5 _,
       hmf.trans hmf4, hsub4, hinv4⟩,
      by
        rw [show x5.mem = x4.mem from rfl] at hΦ5
        omega⟩
  obtain ⟨y, T, he_loop, hrest⟩ :=
    ExecWithin.loop_potential_retain I Φ hbody
      ⟨0, Nat.zero_le _, by simpa using hedge₀, hregs₀, MaintFrame.refl, hs₀, by simpa using hinv₀⟩
  obtain ⟨hIy, hnc, hΦ⟩ := hrest
  obtain ⟨k, hk_le, hedgey, hyregs, hresty⟩ := hIy
  obtain ⟨hymf, hysub, hyinv⟩ := hresty
  rw [Cond.holds_lt, hyregs.h0] at hnc
  have hk_end : k = suf₀.length := (hdrop_zero k hk_le).mp (by omega)
  have := hΦ_eq x₀ 0 (Nat.zero_le _) (by simpa using hedge₀)
  have := hΦ_eq y suf₀.length (le_refl _) (hk_end ▸ hedgey)
  exact ⟨y, T, he_loop, hyregs, hymf, hysub,
    ⟨hyinv.p1, hyinv.l1L, hyinv.l1R, fun h hal hin =>
      hyinv.l2 h hal hin (hk_end.symm ▸ List.drop_length ▸ List.not_mem_nil)⟩, by omega⟩

/-- Execution, frame, invariant restoration, and potential-drop certificate for
`scanGEdgesSideCode`. -/
theorem exec_scanGEdgesSideCode {isLeft : Bool} {P : Params} {w base : ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48} (hregs : MaintRegs P base x)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hmaint : EDCSMaintInv P base x.mem)
    (hpos : 0 < x.mem (base + stackLenSlot false isLeft)) :
    ∃ y T, ExecWithin w (scanGEdgesSideCode isLeft) x y T ∧
      MaintRegs P base y ∧ MaintFrame P base x.mem y.mem ∧ SubgraphInv P base y.mem ∧
      EDCSMaintInv P base y.mem ∧
      T + 35 + memPotMaint P base y.mem ≤ memPotMaint P base x.mem := by
  have hfk := fits_aHK hw
  obtain ⟨x1, e1, hregs1, hv_lt, hrest1⟩ :=
    exec_edcs_popWorkStack false isLeft hw hregs hhdr hp hs hmaint hpos
  obtain ⟨hmf1, hsub1, hpot1, hrest2⟩ := hrest1
  obtain ⟨hp1', hl1, hl2⟩ := hrest2
  simp only [Bool.false_eq_true, ↓reduceIte] at hpot1
  set xV := x1.regs rTmp2
  set scB := if isLeft then aScanDegL P base else aScanDegR P base
  set dB := if isLeft then aDegHL P base else aDegHR P base
  have hp1 := fun h hal hin hgt =>
    (hp1' h hal hin hgt).imp_right fun hr => hr.elim id fun h' => absurd h'.1 (by decide)
  have hhdr1 := hmf1.hdr hhdr
  have hp1_pool := hmf1.pool hp
  have hpsc1 : x1.mem (base + if isLeft then pScanDegL else pScanDegR) = scB := by
    cases isLeft <;> exact hhdr1.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x2, s2⟩ := exec_loadArr_of_ptr (if isLeft then pScanDegL else pScanDegR) scB rVal rTmp2 x1
    hw (by decide) (by decide) hregs1.hb rfl (by cases isLeft <;> decide) hpsc1
    (by cases isLeft <;> simp only [scB, Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
  obtain ⟨x3, s3⟩ := exec_loadArr_of_ptr (if isLeft then pDegHL else pDegHR) dB
    rVal2 rTmp2 x2 hw (by decide) (by decide) s2.base_eq (s2.regs rTmp2 (by decide) (by decide))
    (by cases isLeft <;> decide)
    (s2.mem ▸ by cases isLeft <;> exact hhdr1.ptr_eq (by decide) (by decide) rfl)
    (by cases isLeft <;> simp only [dB, Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
  have rv3 : x3.regs rVal2 = x1.mem (dB + xV) := s3.val_eq.trans (congrFun s2.mem _)
  have hm3 : x3.mem = x1.mem := s3.mem.trans s2.mem
  let x4 := x3.set rVal (x1.mem (scB + xV) - x1.mem (dB + xV))
  have e4 : ExecWithin w (ram[ rVal ← rVal - rVal2 ] : Code .standard 48) x3 x4 1 := by
    refine WP.execWithin ?_
    have : x1.mem (scB + xV) ≤ P.betaScan := by cases isLeft <;>
      first | exact hsub1.scanDegR_le ⟨xV, hv_lt⟩ | exact hsub1.scanDegL_le ⟨xV, hv_lt⟩
    wram_exec [(s3.regs rVal (by decide) (by decide)).trans s2.val_eq, rv3] <;>
      first | rfl | wram_omega [P.hBeta]
  have hr4 (i : Fin 48) (h1 : i ≠ rPtr := by decide) (h2 : i ≠ rVal := by decide)
      (h3 : i ≠ rVal2 := by decide) : x4.regs i = x1.regs i :=
    (by wram_simp [x4, h2] : x4.regs i = _).trans ((s3.regs i h1 h3).trans (s2.regs i h1 h2))
  have hregs4 : MaintRegs P base x4 := hregs1.of_eq (by wram_simp [x4, s3.base_eq]) fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact hr4 _
  have hrv4 : x4.regs rVal = x1.mem (scB + xV) - x1.mem (dB + xV) := by wram_simp [x4]
  by_cases hgt : P.gamma < x1.mem (scB + xV) - x1.mem (dB + xV)
  · have hc_gt : (Cond.lt rGamma rVal).Holds x4 := by rwa [Cond.holds_lt, hregs4.hg, hrv4]
    obtain ⟨x5, e5, b5, hrest5⟩ := exec_storeArr_step
      (ptrSlot := if isLeft then pScanDegL else pScanDegR) (idxVal := xV) (val := x1.mem (dB + xV))
      (idx := rTmp2) (src := rVal2) (x := x4) (by decide) (by decide) hregs4.hb (hr4 rTmp2)
      ((show x4.regs rVal2 = x3.regs rVal2 by wram_simp [x4]).trans rv3)
      (fits_hdr hw (by cases isLeft <;> decide)) ((hm3 ▸ hpsc1).symm ▸ by
        cases isLeft <;> simp only [scB, Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
    obtain ⟨rr5, msc5, fm5⟩ := hrest5
    rw [show x4.mem = x1.mem from hm3, hpsc1] at msc5 fm5
    have hmf5 : MaintFrame P base x1.mem x5.mem := fun a ha => fm5 a (by
      cases isLeft <;> simp only [scB, Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
    obtain ⟨x6, s6⟩ := exec_loadArr_of_ptr (if isLeft then pHeadL else pHeadR)
      (if isLeft then aHeadL P base else aHeadR P base) rEdge rTmp2 x5 hw (by decide) (by decide)
      b5 ((rr5 rTmp2 (by decide)).trans (hr4 rTmp2)) (by cases isLeft <;> decide)
      (by cases isLeft <;> exact (hmf5.hdr hhdr1).ptr_eq (by decide) (by decide) rfl)
      (by cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
    obtain ⟨xs, hch, hmem_xs, hlen_xs⟩ := poolInv_listSide isLeft (hmf5.pool hp1_pool) hv_lt
    have hfm5_out (a : ℕ) (ha : a < aScanDegL P base ∨
        (aActL P base ≤ a ∧ a < aScanDegR P base) ∨ aActR P base ≤ a := by wram_omega) :
        x5.mem a = x1.mem a := fm5 a (by
      cases isLeft <;> simp only [scB, Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;> wram_omega)
    have hsc_oth (sL : Bool) (u : ℕ) (hu : u < if sL then P.nL else P.nR)
        (hne : ¬(isLeft = sL ∧ u = xV)) :
        x5.mem ((if sL then aScanDegL P base else aScanDegR P base) + u) =
          x1.mem ((if sL then aScanDegL P base else aScanDegR P base) + u) :=
      fm5 _ (by cases isLeft <;> cases sL <;>
        simp only [scB, Bool.false_eq_true, ↓reduceIte, true_and] at hv_lt hu hne ⊢ <;> wram_omega)
    have hsub5 : SubgraphInv P base x5.mem := by
      obtain ⟨hinB, hinA, hnumE⟩ :=
        subgraphInv_edge_eq hsub1 (hfm5_out _) (fun _ _ => hfm5_out _) (fun _ _ => hfm5_out _)
      have hadj (sL : Bool) : AdjSideInv (if sL then P.nL else P.nR) P.maxEdges P.betaScan
          (fun j => x5.mem ((if sL then aAdjHL P base else aAdjHR P base) + j))
          (fun k => x5.mem ((if sL then aPosHL P base else aPosHR P base) + k))
          (fun u => x5.mem ((if sL then aDegHL P base else aDegHR P base) + u))
          (fun u => x5.mem ((if sL then aScanDegL P base else aScanDegR P base) + u))
          (fun k => x5.mem ((if sL then aUEnd P base else aVEnd P base) + k))
          (fun k => x5.mem (aInH P base + k)) := by
        have hA := hsub1.adjSide sL hp1_pool
        have hB u (hu : u < if sL then P.nL else P.nR) :
            x5.mem ((if sL then aDegHL P base else aDegHR P base) + u) ≤
              x5.mem ((if sL then aScanDegL P base else aScanDegR P base) + u) ∧
            x5.mem ((if sL then aScanDegL P base else aScanDegR P base) + u) ≤ P.betaScan := by
          rw [hfm5_out ((if sL then aDegHL P base else aDegHR P base) + u)
            (by cases sL <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu ⊢ <;> wram_omega)]
          exact if hEq : isLeft = sL ∧ u = xV then by
            obtain ⟨rfl, rfl⟩ := hEq
            exact msc5.symm ▸ ⟨le_rfl, hA.deg_le xV hu⟩
          else (hsc_oth sL u hu hEq).symm ▸ ⟨hA.scan_ge u hu, hA.scan_le u hu⟩
        cases sL <;> simp only [Bool.false_eq_true, ↓reduceIte] at hA hB ⊢ <;>
          exact { hA.of_eq (fun _ _ => hfm5_out _) (fun _ _ => hfm5_out _) (fun _ _ => hfm5_out _)
            (fun _ _ => rfl) (fun _ _ => hfm5_out _) (fun _ _ => hfm5_out _) with
            scan_ge := fun u hu => (hB u hu).1, scan_le := fun u hu => (hB u hu).2 }
      have hst (isOv sL : Bool) := edcs_stackInv_of_eq isOv sL hsub1 fun _ ha => hfm5_out _ (by
        cases isOv <;> cases sL <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha <;> wram_omega)
      exact SubgraphInv.of_parts hinB hinA hnumE (hadj true) (hadj false)
        (hsub1.actLeft.of_eq (hfm5_out _)
          (fun _ _ => hfm5_out _ (by wram_omega [hsub1.actLCnt_le]))
          (fun _ _ => hfm5_out _) (fun _ _ => hfm5_out _))
        (hsub1.actRight.of_eq (hfm5_out _)
          (fun _ _ => hfm5_out _ (by wram_omega [hsub1.actRCnt_le]))
          (fun _ _ => hfm5_out _) (fun _ _ => hfm5_out _))
        (hst true true) (hst true false) (hst false true) (hst false false)
    have hl1_5 (sL : Bool) (u : Fin (if sL then P.nL else P.nR))
        (hu : P.gamma < x5.mem ((if sL then aScanDegL P base else aScanDegR P base) + u.val) -
          x5.mem ((if sL then aDegHL P base else aDegHR P base) + u.val)) :
        x5.mem ((if sL then aInScL P base else aInScR P base) + u.val) = 1 := by
      have hu_lt := u.isLt
      rw [hfm5_out ((if sL then aDegHL P base else aDegHR P base) + u.val) (by
        cases sL <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu_lt ⊢ <;> wram_omega)] at hu
      rw [hfm5_out ((if sL then aInScL P base else aInScR P base) + u.val)
        (by cases sL <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu_lt ⊢ <;> wram_omega)]
      exact if hEq : isLeft = sL ∧ u.val = xV then by
        obtain ⟨rfl, hux⟩ := hEq
        rw [hux, msc5] at hu
        exact absurd hu (by simp [dB])
      else hl1 sL u (fun _ heq hux => hEq ⟨heq, hux⟩) (hsc_oth sL u.val hu_lt hEq ▸ hu)
    have hinv5 : ScanLoopInv P base xs x5.mem :=
      ⟨fun h hal hin hgt => by
        obtain ⟨hal_eq, hu', hv'⟩ := hmf5.keep_edge h.isLt
        obtain ⟨hu0, hv0⟩ := hp1_pool.ends_lt h (hal_eq.symm.trans hal)
        rw [hu', hv', hfm5_out (aDegHL P base + _), hfm5_out (aDegHR P base + _)] at hgt
        exact hu' ▸ hv' ▸ hfm5_out (aInOvL P base + x1.mem (aUEnd P base + h.val)) ▸
          hfm5_out (aInOvR P base + x1.mem (aVEnd P base + h.val)) ▸
          hp1 h (hal_eq.symm.trans hal) (hfm5_out (aInH P base + h.val) ▸ hin) hgt,
       hl1_5 true, hl1_5 false, fun h hal hin hnot => by
        have hne := fun heq => hnot ((hmem_xs h.val).mpr ⟨h, rfl, hal, heq⟩)
        obtain ⟨hal_eq, hu', hv'⟩ := hmf5.keep_edge h.isLt
        obtain ⟨hu0, hv0⟩ := hp1_pool.ends_lt h (hal_eq.symm.trans hal)
        rw [hu', hv',
          show x5.mem (aScanDegL P base + _) = _ from
            hsc_oth true _ hu0 fun h' => (h'.1 ▸ hne) (hu'.trans h'.2),
          show x5.mem (aScanDegR P base + _) = _ from
            hsc_oth false _ hv0 fun h' => (h'.1 ▸ hne) (hv'.trans h'.2)]
        exact hl2 h (hal_eq.symm.trans hal) (hfm5_out (aInH P base + h.val) ▸ hin)⟩
    have hpot5 : memPotMaint P base x5.mem + P.cSc * (P.gamma + 1) ≤ memPotMaint P base x1.mem := by
      have hsc_drop := Nat.mul_le_mul_left P.cSc (le_trans
        (Nat.add_le_add_left (Nat.add_one_le_iff.mpr hgt) _) <| by
          simpa only [Finset.sum_congr rfl fun (i : Fin (if isLeft then P.nL else P.nR)) _ =>
              show Function.update (fun j => x1.mem (scB + j.val)) ⟨xV, hv_lt⟩
                (x1.mem (dB + xV)) i - x1.mem (dB + i.val) =
                x5.mem (scB + i.val) - x1.mem (dB + i.val) from
                if h : i = ⟨xV, hv_lt⟩ then by simp [h, msc5]
                else by simp [h, fm5 _ fun hc => h (Fin.ext (Nat.add_left_cancel hc))],
            Nat.sub_self, Nat.add_zero] using (Finset.sum_apply_update_add_of_mem
            (Finset.mem_univ (⟨xV, hv_lt⟩ : Fin (if isLeft then P.nL else P.nR)))
            (fun j s => s - x1.mem (dB + j.val)) (fun j => x1.mem (scB + j.val))
            (x1.mem (dB + xV))).le)
      have hhdr5 (s : ℕ) (_ : s < 64 := by decide) := hfm5_out (base + s)
      have heq_f n a (hf : ∀ i < n, x5.mem (a + i) = x1.mem (a + i)) (i : Fin n) := hf i.val i.isLt
      unfold memPotMaint
      simp only [hhdr5 sNumG, hhdr5 sNumH, hhdr5 sOvLLen, hhdr5 sOvRLen, hhdr5 sScLLen,
        hhdr5 sScRLen, heq_f P.nL (aDegHL P base) fun _ _ => hfm5_out _,
        heq_f P.nR (aDegHR P base) fun _ _ => hfm5_out _, Nat.mul_add] at hsc_drop ⊢
      have hadd {a b c d e f k : ℕ} (h : b + k ≤ c) :
          a + (d + b) + e + f + k ≤ a + (d + c) + e + f := by omega
      cases isLeft <;> simp only [scB, dB, Bool.false_eq_true, ↓reduceIte] at fm5 hv_lt hsc_drop
      · simp only [heq_f P.nL (aScanDegL P base) fun _ _ => fm5 _ (by wram_omega)]
        exact hadd hsc_drop
      · simp only [heq_f P.nR (aScanDegR P base) fun _ _ => fm5 _ (by wram_omega),
          Nat.add_comm (P.cSc * ∑ i : Fin P.nL, _)]
        exact hadd hsc_drop
    obtain ⟨y, T, e7, hregs7, hrest7⟩ := exec_scanGEdgesLoop (isLeft := isLeft)
      hw xs hch.nodup (fun k hk => ((hmem_xs k).mp hk).elim fun h ⟨heq, hal, _⟩ =>
        ⟨heq ▸ h.isLt, s6.mem ▸ heq ▸ hal⟩)
      ((s6.val_eq.trans hch.head_eq).trans (by cases xs <;> rfl))
      (fun i hi => by
        by_cases h : i + 1 < xs.length <;> simp [s6.mem, hch.next_eq i hi, h, optSucc])
      (hregs4.of_eq s6.base_eq fun i hi => by rcases hi with rfl | rfl | rfl | rfl | rfl <;>
        exact (s6.regs _ (by decide) (by decide)).trans (rr5 _ (by decide)))
      (s6.mem ▸ hmf5.hdr hhdr1) (s6.mem ▸ hmf5.pool hp1_pool) (s6.mem ▸ hsub5) (s6.mem ▸ hinv5)
    obtain ⟨hmf7, hsub7, hmaint7, hpot7⟩ := hrest7
    rw [s6.mem] at hmf7 hpot7
    have : P.cScFull = 60 * P.maxSide + 100 := rfl
    have := cSc_mul_gamma_succ_ge P
    refine ⟨y, 18 + (5 + (5 + (1 + ((5 + (5 + T)) + 1)))), ?_, hregs7,
      hmf1.trans (hmf5.trans hmf7), hsub7, hmaint7, by omega⟩
    cases isLeft <;> exact e1.seq (s2.exec.seq (s3.exec.seq (e4.seq
      ((e5.seq (s6.exec.seq e7)).branch_pos hc_gt))))
  · have hnc_gt : ¬(Cond.lt rGamma rVal).Holds x4 := by rwa [Cond.holds_lt, hregs4.hg, hrv4]
    have hl1_e sL (u : Fin _) hu := hl1 sL u (fun _ heq hux => by
      subst heq
      exact hgt (hux ▸ hu)) hu
    refine ⟨x4, 18 + (5 + (5 + (1 + (1 + 2)))), ?_, hregs4, hm3.symm ▸ hmf1, hm3 ▸ hsub1,
      hm3 ▸ ⟨hp1, hl1_e true, hl1_e false, hl2⟩, (show x4.mem = x1.mem from hm3).symm ▸ by omega⟩
    cases isLeft <;>
      exact e1.seq (s2.exec.seq (s3.exec.seq (e4.seq ((exec_nop_step rVal x4).branch_neg hnc_gt))))

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
