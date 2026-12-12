/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.EditDistance.Subquadratic.Program
public import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith

/-!
# Phase 2 Verification: Four-Russians Block Lookup-Table Precomputation

Verifies `buildTablesCode`, which enumerates all `S = (3σ)^{2t}` valid input quadruples
`(uCode, vCode, hInCode, vInCode)` and populates `tableH` and `tableV` with the exact base-`3`
encoded `blockTransition` outputs (`TablesLoaded`), using `exec_unpackBase3Digits` and
`exec_cellStepCode` from `Subquadratic.Program`.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.exec_buildTablesCode`: full Phase 2 correctness and
  `76 · S · t² + 3` instruction bound.
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open Cslib.BitString
open Cslib.WordRAM
open FourRussiansTiling
open FourRussiansReg
open FourRussiansCode

attribute [local wram_arith] baseBufHAddr baseTHAddr baseTVAddr baseUAddr baseVAddr baseHAddr
  baseHRowAddr memEndAddr workspaceBound

/-- Prefix invariant during table precomputation: entries `0, …, idx - 1` of `tableH` and `tableV`
hold their decoded `encodedBlockHOut` / `encodedBlockVOut` values. -/
private def TablePrefixLoaded (σ : ℕ) (hσ : 1 ≤ σ) (m n idx : ℕ) (mem : ℕ → ℕ) : Prop :=
  let t := blockSize σ m n
  ∀ j < idx,
    let vInC := j % 3 ^ t
    let hInC := j / 3 ^ t % 3 ^ t
    let vC := j / 3 ^ t / 3 ^ t % σ ^ t
    let uC := j / 3 ^ t / 3 ^ t / σ ^ t
    mem (baseTHAddr σ m n + j) = encodedBlockHOut σ hσ t uC vC hInC vInC ∧
    mem (baseTVAddr σ m n + j) = encodedBlockVOut σ hσ t uC vC hInC vInC

private theorem exec_unpackBufHCode {σ m n w hInCode : ℕ}
    (hw : Fits w (workspaceBound σ m n)) {x : Data 38}
    (hlay : LayoutRegs σ m n x) (hrem : x.regs rRemV = hInCode)
    (hh : hInCode < 3 ^ blockSize σ m n) :
    ∃ y, ExecWithin w unpackBufHCode x y (7 * blockSize σ m n + 3) ∧
      (∀ c : Fin (blockSize σ m n), y.mem (baseBufHAddr m n + c.val) = decodeDiff hInCode c) ∧
      (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + blockSize σ m n) →
        y.mem a = x.mem a) := by
  let t := blockSize σ m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hw
  have hfitT : Fits w t := fits_blockSize hw
  have := baseBufHAddr_add_t_le σ m n
  have hws := hw
  dsimp only [workspaceBound] at hws
  refine WP.exists_execWithin ?_
  wram_exec * [unpackBufHCode]
  wram_call (exec_unpackBase3Digits (σ := σ) (m := m) (n := n) (code := hInCode)
      (dstBase := baseBufHAddr m n) (B := 5) (body := unpackBufHBody) (by decide)
      (by struct_frame hlay) (by wram_simp [hrem]) (by wram_simp)
      (fun k hk st hfr hk_eq hsrem => by
        have h1 : st.regs rOne = 1 := (hfr rOne (by decide)).trans (by wram_simp [hlay.one])
        have h3 : st.regs rThree = 3 := (hfr rThree (by decide)).trans (by wram_simp [hlay.three])
        have hbuf : st.regs rBaseBufH = baseBufHAddr m n :=
          (hfr rBaseBufH (by decide)).trans (by wram_simp [hlay.baseBufH])
        have : hInCode / 3 ^ k / 3 ≤ hInCode := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
        wram_exec * [unpackBufHBody, h1, h3, hbuf, hsrem, hk_eq]
        exact ⟨by wram_simp, by wram_simp [Nat.div_div_eq_div_mul, ← pow_succ],
          by wram_simp [decodeRadix]⟩))
    framed with v₁ m₁ ⟨hbuf₁, hout₁⟩
  exact ⟨by omega, hbuf₁, hout₁⟩

private theorem exec_precompInnerLoopCode {σ m n w vCode : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) (uSym : Fin σ)
    (hPrev : Fin (blockSize σ m n) → ℕ) (vLeft : ℕ)
    {x : Data 38} (hlay : LayoutRegs σ m n x)
    (ha : x.regs rA = uSym.val) (hv : x.regs rVCur = vLeft)
    (hremV : x.regs rRemV = vCode) (hcol : x.regs rCol = 0)
    (hv_lt : vCode < σ ^ blockSize σ m n)
    (hbuf : ∀ c : Fin (blockSize σ m n), x.mem (baseBufHAddr m n + c.val) = hPrev c) :
    ∃ y, ExecWithin w precompInnerLoopCode x y (21 * blockSize σ m n + 2) ∧
      y.regs rVCur = (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft
        (blockSize σ m n) le_rfl).vRight ∧
      (∀ c : Fin (blockSize σ m n), y.mem (baseBufHAddr m n + c.val) =
        (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft
          (blockSize σ m n) le_rfl).hRow c) ∧
      (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + blockSize σ m n) →
        y.mem a = x.mem a) := by
  let t := blockSize σ m n
  have hfitPS : Fits w (σ ^ t) := fits_pow_sigma hw
  have hfitT : Fits w t := fits_blockSize hw
  have := baseBufHAddr_add_t_le σ m n
  have hws := hw
  dsimp only [workspaceBound] at hws
  have hsig_sq : σ ≤ σ ^ 2 := by nlinarith
  let Pinv (k : ℕ) (st : Data 38) : Prop :=
    ∃ hk : k ≤ t,
    st.regs rRemV = vCode / σ ^ k ∧
    st.regs rVCur = (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft k hk).vRight ∧
    (∀ c : Fin t, st.mem (baseBufHAddr m n + c.val) =
      (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft k hk).hRow c) ∧
    (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + t) → st.mem a = x.mem a)
  refine WP.exists_execWithin ?_
  unfold precompInnerLoopCode
  refine WP.loop_count (N := t) (T := 19) Pinv (by decide) hlay.rt
    (by
      rw [hcol]
      exact Nat.zero_le _)
    (by
      rw [hcol]
      exact ⟨Nat.zero_le t, by simp [hremV], hv, hbuf, fun _ _ => rfl⟩) ?_ ?_
  · intro k hk _ mem hk_eq ⟨hk_le, hsrem, hsv, hsbuf, hsout⟩
    wram_simp at hk_eq hsrem hsv hsbuf hsout
    have : vCode / σ ^ k % σ < σ := Nat.mod_lt _ hσ
    have : vCode / σ ^ k / σ ≤ vCode := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    have hread : mem (baseBufHAddr m n + k) =
        (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft k hk_le).hRow ⟨k, hk⟩ :=
      hsbuf ⟨k, hk⟩
    wram_exec * [precompInnerBody, hlay.rsig, hlay.baseBufH, hsrem, hk_eq, hread]
    have hdec : decide (uSym.val = vCode / σ ^ k % σ) =
        decide (uSym = decodeSym σ hσ vCode ⟨k, hk⟩) := by
      simp [decodeSym, decodeRadix, Fin.ext_iff]
    wram_call (exec_cellStepCode (w := w) (by wram_simp [hlay.zero]) (by wram_simp [hlay.two])
        (by fits)) framed with v₁ m₁ ⟨hm₁, hv₁⟩
    wram_simp [ha, hsv, hread] at hm₁ hv₁
    wram_exec * [hlay.one, hk_eq]
    refine ⟨by wram_simp, hk, by wram_simp [Nat.div_div_eq_div_mul, ← pow_succ], ?_,
      fun c => ?_, fun a ha' => by update_simp [hm₁] using hsout a ha'⟩
    · wram_simp [hv₁, hdec]
      rfl
    · wram_simp [hm₁, hdec]
      dsimp only [rowStepPrefix]
      by_cases hck : c.val = k
      · obtain rfl : c = ⟨k, hk⟩ := Fin.ext hck
        update_simp
      · update_simp using hsbuf c
  · intro _ _ _ ⟨_, _, hyv, hybuf, hyout⟩
    refine ⟨?_, hyv, hybuf, hyout⟩
    rw [hcol]
    omega

private theorem packRadix_vOut_step {σ t w r : ℕ} {uF vF : Fin t → Fin σ} {hF vInF : Fin t → ℕ}
    (hfitP3 : Fits w (3 ^ t)) (hr : r < t) :
    let vRight := (rowStepPrefix (uF ⟨r, hr⟩) vF
      (blockTransitionPrefix uF vF hF vInF r hr.le).hOut (vInF ⟨r, hr⟩) t le_rfl).vRight
    let prevPack := packRadix 3 r fun i =>
      if hi : i < t then (blockTransitionPrefix uF vF hF vInF r hr.le).vOut ⟨i, hi⟩ else 0
    let nextPack := packRadix 3 (r + 1) fun i =>
      if hi : i < t then (blockTransitionPrefix uF vF hF vInF (r + 1) hr).vOut ⟨i, hi⟩ else 0
    Fits w (vRight * 3 ^ r) ∧ Fits w (prevPack + vRight * 3 ^ r) ∧ Fits w (3 ^ r * 3) ∧
      prevPack + vRight * 3 ^ r = nextPack := by
  intro vRight prevPack nextPack
  let gNext : ℕ → ℕ := fun i =>
    if hi : i < t then (blockTransitionPrefix uF vF hF vInF (r + 1) hr).vOut ⟨i, hi⟩ else 0
  have hgNext_r : gNext r = vRight := by
    dsimp only [gNext, vRight]
    rw [dite_eq_left hr]
    dsimp only [blockTransitionPrefix]
    update_simp
  have hpack_eq : prevPack = packRadix 3 r gNext := by
    dsimp only [prevPack, packRadix]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i < r := Finset.mem_range.mp hi
    have hit : i < t := by omega
    dsimp only [gNext]
    rw [dite_eq_left hit, dite_eq_left hit]
    dsimp only [blockTransitionPrefix]
    update_simp
  obtain ⟨hfMul', hfAdd', hf3r1⟩ := fits_packRadix_step hfitP3 gNext
    (fun i hi => by
      dsimp only [gNext]
      rw [dite_eq_left hi]
      have := blockTransitionPrefix_vOut_le_two uF vF hF vInF (r + 1) hr ⟨i, hi⟩
      omega) hr
  refine ⟨hgNext_r ▸ hfMul', ?_, hf3r1, ?_⟩
  · rw [hpack_eq, ← hgNext_r]
    exact hfAdd'
  · rw [hpack_eq, ← hgNext_r]
    exact (Finset.sum_range_succ _ _).symm

private theorem exec_precompOuterLoopCode {σ m n w uCode vCode hInCode vInCode : ℕ}
    (hσ : 1 ≤ σ) (hw : Fits w (workspaceBound σ m n)) {x : Data 38}
    (hlay : LayoutRegs σ m n x)
    (hu : x.regs rRemU = uCode) (hv : x.regs rVCode = vCode)
    (hvi : x.regs rRemVIn = vInCode)
    (hu_lt : uCode < σ ^ blockSize σ m n) (hv_lt : vCode < σ ^ blockSize σ m n)
    (hvi_lt : vInCode < 3 ^ blockSize σ m n)
    (hbuf : ∀ c : Fin (blockSize σ m n), x.mem (baseBufHAddr m n + c.val) = decodeDiff hInCode c) :
    ∃ y, ExecWithin w precompOuterLoopCode x y
        (21 * (blockSize σ m n) ^ 2 + 14 * blockSize σ m n + 5) ∧
      y.regs rOutCode = encodedBlockVOut σ hσ (blockSize σ m n) uCode vCode hInCode vInCode ∧
      (∀ c : Fin (blockSize σ m n), y.mem (baseBufHAddr m n + c.val) =
        (blockTransition (t := blockSize σ m n) (decodeSym σ hσ uCode) (decodeSym σ hσ vCode)
          (decodeDiff hInCode) (decodeDiff vInCode)).hOut c) ∧
      (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + blockSize σ m n) →
        y.mem a = x.mem a) := by
  let t := blockSize σ m n
  let uF := decodeSym σ hσ uCode (t := t)
  let vF := decodeSym σ hσ vCode (t := t)
  let hF := decodeDiff hInCode (t := t)
  let vInF := decodeDiff vInCode (t := t)
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hw
  have hfitPS : Fits w (σ ^ t) := fits_pow_sigma hw
  have hfitT : Fits w t := fits_blockSize hw
  have hws := hw
  dsimp only [workspaceBound] at hws
  have hsig_sq : σ ≤ σ ^ 2 := by nlinarith
  let Pinv (r : ℕ) (st : Data 38) : Prop :=
    ∃ hr : r ≤ t,
    st.regs rRemU = uCode / σ ^ r ∧ st.regs rRemVIn = vInCode / 3 ^ r ∧
    st.regs rPow = 3 ^ r ∧
    st.regs rOutCode = packRadix 3 r (fun i =>
      if hi : i < t then (blockTransitionPrefix uF vF hF vInF r hr).vOut ⟨i, hi⟩ else 0) ∧
    (∀ c : Fin t, st.mem (baseBufHAddr m n + c.val) =
      (blockTransitionPrefix uF vF hF vInF r hr).hOut c) ∧
    (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + t) → st.mem a = x.mem a)
  refine WP.exists_execWithin ?_
  wram_exec * [precompOuterLoopCode]
  refine WP.loop_count (N := t) (T := 21 * t + 12) Pinv (by decide) (by wram_simp [hlay.rt, t])
    (by wram_simp [Nat.zero_le])
    ⟨Nat.zero_le t, by wram_simp [hu, pow_zero, Nat.div_one],
      by wram_simp [hvi, pow_zero, Nat.div_one], by wram_simp [pow_zero],
      by wram_simp [packRadix, Finset.range_zero, Finset.sum_empty], hbuf, fun _ _ => rfl⟩ ?_ ?_
  · intro r hr _ _ hr_eq ⟨hr_le, hsremU, hsremVIn, hspow, hsoutC, hsbuf, hsoutM⟩
    wram_simp at hr_eq hsremU hsremVIn hspow hsoutC hsbuf hsoutM
    have : uCode / σ ^ r % σ < σ := Nat.mod_lt _ hσ
    have : uCode / σ ^ r / σ ≤ uCode := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    have : vInCode / 3 ^ r / 3 ≤ vInCode := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    wram_exec * [precompOuterBody, radixAccumStep, hlay.rsig, hlay.three, hsremU, hsremVIn, hv]
    wram_call (exec_precompInnerLoopCode hσ hw (uF ⟨r, hr⟩)
        (blockTransitionPrefix uF vF hF vInF r hr_le).hOut (vInF ⟨r, hr⟩)
        (by struct_frame hlay) (by wram_simp [uF, decodeSym, decodeRadix])
        (by wram_simp [vInF, decodeDiff, decodeRadix]) (by wram_simp) (by wram_simp) hv_lt
        (fun c => by wram_simp [hsbuf c])) framed with v₂ m₂ ⟨hv₂, hbuf₂, hout₂⟩
    obtain ⟨hfMul, hfAdd, hf3r1, hpack_step⟩ :=
      packRadix_vOut_step (uF := uF) (vF := vF) (hF := hF) (vInF := vInF) hfitP3 hr
    wram_exec * [radixAccumStep, hlay.one, hlay.three, hspow, hv₂, hsoutC, hr_eq]
    refine ⟨by wram_simp, hr, by wram_simp [Nat.div_div_eq_div_mul, ← pow_succ],
      by wram_simp [Nat.div_div_eq_div_mul, ← pow_succ],
      by wram_simp [pow_succ], ?_, fun c => ?_, fun a ha' => ?_⟩
    · wram_simp
      exact hpack_step
    · wram_simp
      exact hbuf₂ c
    · wram_simp
      exact (hout₂ a ha').trans (hsoutM a ha')
  · intro _ _ _ ⟨_, _, _, _, hyoutC, hybuf, hyoutM⟩
    refine ⟨?_, hyoutC, hybuf, hyoutM⟩
    wram_simp
    dsimp only [t]
    nlinarith

private theorem exec_packBufHCode {σ m n w : ℕ}
    (hw : Fits w (workspaceBound σ m n)) (f : Fin (blockSize σ m n) → ℕ)
    (hf : ∀ c, f c ≤ 2) {x : Data 38} (hlay : LayoutRegs σ m n x)
    (hbuf : ∀ c : Fin (blockSize σ m n), x.mem (baseBufHAddr m n + c.val) = f c) :
    ∃ y, ExecWithin w packBufHCode x y (8 * blockSize σ m n + 5) ∧
      y.mem = x.mem ∧
      y.regs rOutCode = packRadix 3 (blockSize σ m n)
        (fun c => if hc : c < blockSize σ m n then f ⟨c, hc⟩ else 0) := by
  let t := blockSize σ m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hw
  have hfitT : Fits w t := fits_blockSize hw
  have := baseBufHAddr_add_t_le σ m n
  have hws := hw
  dsimp only [workspaceBound] at hws
  let g : ℕ → ℕ := fun c => if hc : c < t then f ⟨c, hc⟩ else 0
  let Pinv (k : ℕ) (st : Data 38) : Prop :=
    st.mem = x.mem ∧ st.regs rPow = 3 ^ k ∧ st.regs rOutCode = packRadix 3 k g
  refine WP.exists_execWithin ?_
  wram_exec * [packBufHCode]
  refine WP.loop_count (N := t) (T := 6) Pinv (by decide) (by wram_simp [hlay.rt, t])
    (by wram_simp [Nat.zero_le])
    ⟨rfl, by wram_simp [pow_zero], by wram_simp [packRadix, Finset.range_zero, Finset.sum_empty]⟩
    ?_ ?_
  · intro k hk _ mem hk_eq ⟨hsmem, hspow, hsoutC⟩
    wram_simp at hk_eq hsmem hspow hsoutC
    have hread : mem (baseBufHAddr m n + k) = g k := by
      rw [hsmem, hbuf ⟨k, hk⟩]
      dsimp only [g]
      rw [dite_eq_left hk]
    obtain ⟨hfMul, hfAdd, hf3k1⟩ := fits_packRadix_step hfitP3 g (fun i hi => by
      dsimp only [g]
      rw [dite_eq_left hi]
      have := hf ⟨i, hi⟩
      omega) hk
    wram_exec * [packBufHBody, radixAccumStep, hlay.one, hlay.three, hlay.baseBufH,
      hspow, hsoutC, hk_eq, hread]
    exact ⟨by wram_simp, by wram_simp [hsmem], by wram_simp [pow_succ],
      by wram_simp [packRadix, Finset.sum_range_succ]⟩
  · intro _ _ _ ⟨hymem, _, hyoutC⟩
    refine ⟨?_, hymem, hyoutC⟩
    wram_simp
    omega

private theorem exec_buildTablesBody {σ m n w idx : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) {x st : Data 38}
    (hslay : LayoutRegs σ m n st) (hidx_eq : st.regs rIdx = idx) (hidx : idx < tableSize σ m n)
    (hsin : ∀ a < baseBufHAddr m n, st.mem a = x.mem a)
    (hstab : TablePrefixLoaded σ hσ m n idx st.mem) :
    let t := blockSize σ m n
    ∃ y, ExecWithin w buildTablesBody st y (21 * t ^ 2 + 29 * t + 24) ∧
      y.regs rIdx = idx + 1 ∧
      (∀ a < baseBufHAddr m n, y.mem a = x.mem a) ∧
      TablePrefixLoaded σ hσ m n (idx + 1) y.mem := by
  let t := blockSize σ m n
  let S := tableSize σ m n
  have hfitS : Fits w S := fits_tableSize hw
  have := baseTHAddr_add_S_le σ m n
  have := baseTVAddr_add_S_le σ m n
  obtain ⟨hu_lt, hv_lt, hh_lt, hvi_lt, _⟩ := flatBlockIdx_decode (t := t) hidx
  let vInC := idx % 3 ^ t
  let q1 := idx / 3 ^ t
  let hInC := q1 % 3 ^ t
  let q2 := q1 / 3 ^ t
  let vC := q2 % σ ^ t
  let uC := q2 / σ ^ t
  have : vInC ≤ idx := Nat.mod_le _ _
  have : q1 ≤ idx := Nat.div_le_self _ _
  have : hInC ≤ q1 := Nat.mod_le _ _
  have : q2 ≤ q1 := Nat.div_le_self _ _
  have : vC ≤ q2 := Nat.mod_le _ _
  have : uC ≤ q2 := Nat.div_le_self _ _
  refine WP.exists_execWithin ?_
  wram_exec * [buildTablesBody, hslay.rp3, hslay.rps, hidx_eq]
  wram_call (exec_unpackBufHCode hw (by struct_frame hslay) (by wram_simp [hInC, q1, t]) hh_lt)
    framed with v₂ m₂ ⟨hbuf₂, hout₂⟩
  refine WP.seq ?_
  wram_call (exec_precompOuterLoopCode hσ hw (by struct_frame hslay)
      (by wram_simp [uC, q2, q1, t]) (by wram_simp [vC, q2, q1, t]) (by wram_simp [vInC, t])
      hu_lt hv_lt hvi_lt
      (by
        wram_simp
        exact hbuf₂)) framed with v₃ m₃ ⟨hvOut₃, hbuf₃, hout₃⟩
  wram_exec * [hslay.baseTV, hidx_eq, hvOut₃]
  have hs4_buf : ∀ c : Fin t, Function.update m₃ (baseTVAddr σ m n + idx)
      (encodedBlockVOut σ hσ t uC vC hInC vInC) (baseBufHAddr m n + c.val) =
      (blockTransition (t := t) (decodeSym σ hσ uC) (decodeSym σ hσ vC)
        (decodeDiff hInC) (decodeDiff vInC)).hOut c := fun c => by
    have := c.isLt
    update_simp using hbuf₃ c
  wram_call (exec_packBufHCode hw _ (blockTransition_hOut_le_two _ _ _ _) (by struct_frame hslay)
      (by update_simp using hs4_buf)) framed with v₅ m₅ ⟨hm₅, hhOut₅⟩
  wram_exec * [hslay.baseTH, hslay.one, hidx_eq, hhOut₅]
  refine ⟨by wram_simp, fun a ha => by
      update_simp [hm₅] using (hout₃ a (by omega)).trans ((hout₂ a (by omega)).trans (hsin a ha)),
    fun j hj => ?_⟩
  wram_simp [Data.write_mem, hm₅]
  by_cases hji : j = idx
  · subst hji
    exact ⟨by update_simp, by update_simp⟩
  · obtain ⟨hTHj, hTVj⟩ := hstab j (by omega)
    refine ⟨?_, ?_⟩
    · update_simp
      rw [hout₃ _ (by wram_omega), hout₂ _ (by wram_omega)]
      exact hTHj
    · update_simp
      rw [hout₃ _ (by wram_omega), hout₂ _ (by wram_omega)]
      exact hTVj

/-- Phase 2 execution: `buildTablesCode` precomputes `tableH` and `tableV` (`TablesLoaded`) in
at most `76 · S · t² + 3` instructions while preserving memory below `baseBufHAddr`. -/
theorem exec_buildTablesCode {σ m n w : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) {x : Data 38}
    (hlay : LayoutRegs σ m n x) :
    ∃ y, ExecWithin w buildTablesCode x y
        (76 * (tableSize σ m n * (blockSize σ m n) ^ 2) + 3) ∧
      LayoutRegs σ m n y ∧
      (∀ a < baseBufHAddr m n, y.mem a = x.mem a) ∧
      TablesLoaded σ hσ m n y.mem := by
  let t := blockSize σ m n
  let S := tableSize σ m n
  have ht_pos : 1 ≤ t := blockSize_pos σ m n
  let Pinv (idx : ℕ) (st : Data 38) : Prop :=
    (∀ a < baseBufHAddr m n, st.mem a = x.mem a) ∧
    TablePrefixLoaded σ hσ m n idx st.mem
  refine WP.exists_execWithin ?_
  wram_exec * [buildTablesCode]
  refine WP.loop_count (N := S) (T := 21 * t ^ 2 + 29 * t + 24) Pinv (by decide)
    (by wram_simp [hlay.rs, S]) (by wram_simp [Nat.zero_le])
    ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro idx hidx _ _ hidx_eq ⟨hsin, hstab⟩
    wram_simp at hidx_eq hsin hstab
    wram_call (exec_buildTablesBody hσ hw (by struct_frame hlay) (by wram_simp [hidx_eq]) hidx
        (by update_simp using hsin) (by update_simp using hstab))
      framed with v₁ m₁ ⟨hzidx, hzin, hztab⟩
    exact ⟨le_rfl, by wram_simp [hzidx], by update_simp using hzin, by update_simp using hztab⟩
  · intro _ _ _ ⟨hyin, hytab⟩
    have hstep_bd : 1 + (S * (21 * t ^ 2 + 29 * t + 24 + 2) + 2) ≤ 76 * (S * t ^ 2) + 3 := by
      have hpoly : 21 * t ^ 2 + 29 * t + 26 ≤ 76 * t ^ 2 := by nlinarith
      have hmul : S * (21 * t ^ 2 + 29 * t + 26) ≤ S * (76 * t ^ 2) := Nat.mul_le_mul_left S hpoly
      nlinarith
    refine ⟨?_, by struct_frame hlay, hyin, ?_⟩
    · wram_simp
      linarith [hstep_bd]
    · intro uC vC hInC vInC hu hv hh hvi
      have htab := hytab _ (flatBlockIdx_lt hu hv hh hvi)
      obtain ⟨hmod1, hmod2, hmod3, hdiv3⟩ := flatBlockIdx_decode_eq (uC := uC) hv hh hvi
      simpa only [t, hmod1, hmod2, hmod3, hdiv3] using htab

end Cslib.Algorithms.WordRAM.EditDistance
