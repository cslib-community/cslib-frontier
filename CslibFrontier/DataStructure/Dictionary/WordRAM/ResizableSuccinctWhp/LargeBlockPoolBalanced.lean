/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolState
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Logic.Function.UpdateKernel

/-!
# `CoreValid` Preservation for `BlockPoolState` Rebalancing Primitives

All definitions and theorems in this module are **original**. They prove `CoreValid` and logical
coordinate lookup preservation across the single-step rebalancing primitives (`actStepOne`,
`maybeStartBktJob`, `topSwapStepOne`, `topCleanOne`) of `BlockPoolState` as an intermediate step
toward `#3167` and `#5356` (motivated by [BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–5;
no Word-RAM running-time, metadata-space, or dictionary theorem is proved here).

## Main results

* `BlockPoolState.CoreValid.actStepOne_spec`: advancing an active promotion or demotion job
  (assuming `actCode b = K → q b < maxSlabs`) preserves `CoreValid`, `nSide`, `bktCount`, and every
  live lookup across `applySwaps osw.toList`.
* `BlockPoolState.CoreValid.maybeStartBktJob_spec`: starting a promotion or demotion job on an idle
  bucket preserves `CoreValid`, `nSide`, `bktCount`, and every live `toPhys` coordinate (`0` swaps).
* `BlockPoolState.CoreValid.topSwapStepOne_spec`: advancing or committing an active top-boundary
  swap preserves `CoreValid`, `nSide`, `bktCount`, and every live lookup across
  `applySwaps osw.toList`.
* `BlockPoolState.CoreValid.topCleanOne_spec`: executing one top-boundary cleaning step (assuming
  `actCode b = K → q b < maxSlabs` for every `b < M`) preserves `CoreValid`, `nSide`, `bktCount`,
  and every live lookup across `applySwaps osw.toList`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–5][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Finset

namespace BlockPoolState

private theorem circOffset_add_shift {M hd shift rk k k' : ℕ}
    (hrk : rk < M) (hk' : k' < M) (hmod : (hd + shift + k') % M = (hd + k) % M)
    (heq : circOffset M hd rk = k) :
    circOffset M ((hd + shift) % M) rk = k' := by
  have hrew : ((hd + shift) % M + k') % M = rk := by
    rw [Nat.mod_add_mod, hmod, ← heq, add_circOffset_mod hrk]
  exact hrew ▸ circOffset_add_mod hk'

private theorem div_mod_of_between {loc v K : ℕ}
    (h1 : v * K ≤ loc) (h2 : loc < (v + 1) * K) :
    loc / K = v ∧ loc % K = loc - v * K := by
  have hdv : loc / K = v := Nat.div_eq_of_lt_le h1 h2
  have := Nat.div_add_mod loc K
  rw [hdv, Nat.mul_comm] at this
  exact ⟨hdv, by omega⟩

private theorem swap_lt_iff {S D B P : ℕ} (hS : S < B) (hD : D < B) :
    Equiv.swap S D P < B ↔ P < B := by
  rw [Equiv.swap_apply_def]; split_ifs <;> omega

private theorem swap_le_iff {S D B P : ℕ} (hS : S ≤ B) (hD : D ≤ B) :
    Equiv.swap S D P ≤ B ↔ P ≤ B := by
  rw [Equiv.swap_apply_def]; split_ifs <;> omega

private theorem CoreValid.blkTag_lt_top_of_retag {bp : BlockPoolState} (hv : bp.CoreValid)
    (bp' : BlockPoolState) {P₀ : ℕ} (hP₀_lt : P₀ < bp.bFull)
    (hBf : bp'.bFull = bp.bFull) (htP₀ : bp'.blkTag P₀ < 3)
    (htag_ne : ∀ P ≠ P₀, bp'.blkTag P = bp.blkTag P) :
    (∀ P < bp'.bFull, bp'.blkTag P < 3) ∧ bp'.blkTag bp'.bFull = 0 := by
  refine ⟨fun P hP => ?_, ?_⟩
  · rw [hBf] at hP
    by_cases hPe : P = P₀
    · exact hPe ▸ htP₀
    · rw [htag_ne P hPe]; exact hv.blkTag_lt P hP
  · rw [hBf, htag_ne bp.bFull (ne_of_lt hP₀_lt).symm]; exact hv.blkTag_top

private theorem CoreValid.bkt_bounds_of_single_bkt {bp : BlockPoolState} (hv : bp.CoreValid)
    (bp' : BlockPoolState) {b : ℕ} (hM : bp'.M = bp.M) (hK : bp'.K = bp.K)
    (hms : bp'.maxSlabs = bp.maxSlabs)
    (hb_ok : bp'.q b ≤ bp'.maxSlabs ∧ bp'.r b < 6 * bp'.K ∧ bp'.head b < 6 * bp'.K ∧
      bp'.actCode b ≤ 2 * bp'.K ∧ bp'.actCur b ≤ bp'.r b)
    (hq_ne : ∀ b' ≠ b, bp'.q b' = bp.q b') (hr_ne : ∀ b' ≠ b, bp'.r b' = bp.r b')
    (hhd_ne : ∀ b' ≠ b, bp'.head b' = bp.head b')
    (hac_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b') :
    ∀ b' < bp'.M, bp'.q b' ≤ bp'.maxSlabs ∧ bp'.r b' < 6 * bp'.K ∧ bp'.head b' < 6 * bp'.K ∧
      bp'.actCode b' ≤ 2 * bp'.K ∧ bp'.actCur b' ≤ bp'.r b' := fun b' hb' => by
  by_cases he : b' = b
  · exact he ▸ hb_ok
  · rw [hM] at hb'
    rw [hq_ne b' he, hr_ne b' he, hhd_ne b' he, hac_ne b' he, actCur_of_eq hK (hac_ne b' he),
      hK, hms]
    exact hv.bkt_bounds b' hb'

private theorem CoreValid.retag_preserves_unres {bp : BlockPoolState} (hv : bp.CoreValid)
    (bp' : BlockPoolState) {P₀ : ℕ} (hP₀_ne0 : bp.blkTag P₀ ≠ 0) (hP₀_ne0' : bp'.blkTag P₀ ≠ 0)
    (hBf : bp'.bFull = bp.bFull) (huL : bp'.unresLen = bp.unresLen)
    (huS : bp'.unresStack = bp.unresStack)
    (htag : ∀ P ≠ P₀, bp'.blkTag P = bp.blkTag P)
    (hm1 : ∀ P ≠ P₀, bp'.blkMeta1 P = bp.blkMeta1 P) :
    (∀ i < bp'.unresLen, bp'.unresStack i < bp'.bFull ∧
      bp'.blkTag (bp'.unresStack i) = 0 ∧ bp'.blkMeta1 (bp'.unresStack i) = i) ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 0 →
      bp'.blkMeta1 P < bp'.unresLen ∧ bp'.unresStack (bp'.blkMeta1 P) = P) := by
  refine ⟨fun i hi => ?_, fun P hP ht0 => ?_⟩
  · rw [huL] at hi; obtain ⟨a1, a2, a3⟩ := hv.unres_fwd i hi
    have hne : bp.unresStack i ≠ P₀ := fun h => hP₀_ne0 (h ▸ a2)
    rw [huS, hBf, htag _ hne, hm1 _ hne]; exact ⟨a1, a2, a3⟩
  · have hne : P ≠ P₀ := fun h => hP₀_ne0' (h ▸ ht0)
    rw [hBf] at hP; rw [htag P hne] at ht0; rw [huL, huS, hm1 P hne]
    exact hv.unres_bwd P hP ht0

private theorem CoreValid.retag_preserves_slab {bp : BlockPoolState} (hv : bp.CoreValid)
    (bp' : BlockPoolState) {P₀ : ℕ} (hP₀_ne1 : bp.blkTag P₀ ≠ 1) (hP₀_ne1' : bp'.blkTag P₀ ≠ 1)
    (hM : bp'.M = bp.M) (hBf : bp'.bFull = bp.bFull)
    (hq : bp'.q = bp.q) (hsl : bp'.slabOf = bp.slabOf) (hm2 : bp'.blkMeta2 = bp.blkMeta2)
    (htag : ∀ P ≠ P₀, bp'.blkTag P = bp.blkTag P)
    (hm1 : ∀ P < bp.bFull, bp.blkTag P = 1 → bp'.blkMeta1 P = bp.blkMeta1 P) :
    (∀ b < bp'.M, ∀ vp < bp'.q b, bp'.slabOf b vp < bp'.bFull ∧
      bp'.blkTag (bp'.slabOf b vp) = 1 ∧ bp'.blkMeta1 (bp'.slabOf b vp) = b ∧
      bp'.blkMeta2 (bp'.slabOf b vp) = vp) ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 1 → bp'.blkMeta1 P < bp'.M ∧
      bp'.blkMeta2 P < bp'.q (bp'.blkMeta1 P) ∧
      bp'.slabOf (bp'.blkMeta1 P) (bp'.blkMeta2 P) = P) := by
  refine ⟨fun b hb vp hvp => ?_, fun P hP ht1 => ?_⟩
  · rw [hM] at hb; rw [hq] at hvp; obtain ⟨a1, a2, a3, a4⟩ := hv.slab_fwd b hb vp hvp
    have hne : bp.slabOf b vp ≠ P₀ := fun h => hP₀_ne1 (h ▸ a2)
    rw [hsl, hBf, htag _ hne, hm1 _ a1 a2, hm2]; exact ⟨a1, a2, a3, a4⟩
  · have hne : P ≠ P₀ := fun h => hP₀_ne1' (h ▸ ht1)
    rw [hBf] at hP; rw [htag P hne] at ht1
    rw [hM, hq, hsl, hm1 P hP ht1, hm2]; exact hv.slab_bwd P hP ht1

private theorem CoreValid.retag_preserves_topSwap {bp : BlockPoolState} (hv : bp.CoreValid)
    (bp' : BlockPoolState) {P₀ : ℕ} (hP₀_ne0 : bp.blkTag P₀ ≠ 0)
    (hK : bp'.K = bp.K) (hBf : bp'.bFull = bp.bFull)
    (htsa : bp'.topSwapAct = bp.topSwapAct) (htss : bp'.topSwapSrc = bp.topSwapSrc)
    (htsd : bp'.topSwapDst = bp.topSwapDst) (htsc : bp'.topSwapCur = bp.topSwapCur)
    (htag : ∀ P ≠ P₀, bp'.blkTag P = bp.blkTag P) :
    bp'.topSwapAct = 1 → bp'.topSwapCur < bp'.K ∧ bp'.topSwapSrc < bp'.bFull ∧
      bp'.topSwapDst < bp'.bFull ∧ bp'.blkTag bp'.topSwapDst = 0 ∧
      bp'.topSwapSrc ≠ bp'.topSwapDst := fun ha => by
  rw [htsa] at ha; obtain ⟨a1, a2, a3, a4, a5⟩ := hv.topSwap_valid ha
  have hne : bp.topSwapDst ≠ P₀ := fun h => hP₀_ne0 (h ▸ a4)
  rw [hK, hBf, htss, htsd, htsc, htag _ hne]; exact ⟨a1, a2, a3, a4, a5⟩

private theorem CoreValid.retag_act_same {bp : BlockPoolState} (hv : bp.CoreValid)
    (bp' : BlockPoolState) {b : ℕ} (hc0 : bp.actCode b ≠ 0) (hc0' : bp'.actCode b ≠ 0)
    (hM : bp'.M = bp.M) (hBf : bp'.bFull = bp.bFull)
    (hab : bp'.actBlk = bp.actBlk) (hbt : bp'.blkTag = bp.blkTag)
    (hm1 : bp'.blkMeta1 = bp.blkMeta1)
    (hac_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b') :
    (∀ b' < bp'.M, bp'.actCode b' ≠ 0 →
      bp'.actBlk b' < bp'.bFull ∧ bp'.blkTag (bp'.actBlk b') = 2 ∧
      bp'.blkMeta1 (bp'.actBlk b') = b') ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 2 →
      bp'.blkMeta1 P < bp'.M ∧ bp'.actCode (bp'.blkMeta1 P) ≠ 0 ∧
      bp'.actBlk (bp'.blkMeta1 P) = P) := by
  refine ⟨fun b' hb' hne => ?_, fun P hP ht2 => ?_⟩
  · rw [hM] at hb'; rw [hab, hBf, hbt, hm1]
    by_cases he : b' = b
    · obtain rfl := he; exact hv.act_fwd b' hb' hc0
    · rw [hac_ne b' he] at hne; exact hv.act_fwd b' hb' hne
  · rw [hBf] at hP; rw [hbt] at ht2; rw [hM, hab, hm1]
    obtain ⟨a1, a2, a3⟩ := hv.act_bwd P hP ht2
    refine ⟨a1, ?_, a3⟩
    by_cases he : bp.blkMeta1 P = b
    · exact he.symm ▸ hc0'
    · rw [hac_ne _ he]; exact a2

private theorem CoreValid.retag_act_remove {bp : BlockPoolState} (hv : bp.CoreValid)
    (bp' : BlockPoolState) {b P_act : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b ≠ 0)
    (hPa : bp.actBlk b = P_act) (hM : bp'.M = bp.M) (hBf : bp'.bFull = bp.bFull)
    (hab : bp'.actBlk = bp.actBlk) (hac_b : bp'.actCode b = 0)
    (hac_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b')
    (hbt_P : bp'.blkTag P_act ≠ 2) (hbt_ne : ∀ P ≠ P_act, bp'.blkTag P = bp.blkTag P)
    (hm1_ne : ∀ P ≠ P_act, bp'.blkMeta1 P = bp.blkMeta1 P) :
    (∀ b' < bp'.M, bp'.actCode b' ≠ 0 →
      bp'.actBlk b' < bp'.bFull ∧ bp'.blkTag (bp'.actBlk b') = 2 ∧
      bp'.blkMeta1 (bp'.actBlk b') = b') ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 2 →
      bp'.blkMeta1 P < bp'.M ∧ bp'.actCode (bp'.blkMeta1 P) ≠ 0 ∧
      bp'.actBlk (bp'.blkMeta1 P) = P) := by
  have hP_m1 : bp.blkMeta1 P_act = b := hPa ▸ (hv.act_fwd b hb hc0).2.2
  refine ⟨fun b' hb' hne => ?_, fun P hP ht2 => ?_⟩
  · rw [hM] at hb'
    have hbe : b' ≠ b := fun h => hne (h ▸ hac_b)
    rw [hac_ne b' hbe] at hne
    obtain ⟨a1, a2, a3⟩ := hv.act_fwd b' hb' hne
    have hneP : bp.actBlk b' ≠ P_act := fun h => hbe (a3.symm.trans (h ▸ hP_m1))
    rw [hab, hBf, hbt_ne _ hneP, hm1_ne _ hneP]; exact ⟨a1, a2, a3⟩
  · rw [hBf] at hP
    have hneP : P ≠ P_act := fun h => hbt_P (h ▸ ht2)
    rw [hbt_ne P hneP] at ht2
    obtain ⟨a1, a2, a3⟩ := hv.act_bwd P hP ht2
    have hbm : bp.blkMeta1 P ≠ b := fun h => hneP (a3.symm.trans (by rw [h, hPa]))
    rw [hM, hab, hm1_ne P hneP, hac_ne _ hbm]; exact ⟨a1, a2, a3⟩

private theorem CoreValid.retag_act_add {bp : BlockPoolState} (hv : bp.CoreValid)
    (bp' : BlockPoolState) {b P_act : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0)
    (hP_lt : P_act < bp.bFull) (hP_ne2 : bp.blkTag P_act ≠ 2)
    (hM : bp'.M = bp.M) (hBf : bp'.bFull = bp.bFull)
    (hab_b : bp'.actBlk b = P_act) (hab_ne : ∀ b' ≠ b, bp'.actBlk b' = bp.actBlk b')
    (hac_b : bp'.actCode b ≠ 0) (hac_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b')
    (hbt_P : bp'.blkTag P_act = 2) (hbt_ne : ∀ P ≠ P_act, bp'.blkTag P = bp.blkTag P)
    (hm1_P : bp'.blkMeta1 P_act = b)
    (hm1_2 : ∀ P < bp.bFull, bp.blkTag P = 2 → bp'.blkMeta1 P = bp.blkMeta1 P) :
    (∀ b' < bp'.M, bp'.actCode b' ≠ 0 →
      bp'.actBlk b' < bp'.bFull ∧ bp'.blkTag (bp'.actBlk b') = 2 ∧
      bp'.blkMeta1 (bp'.actBlk b') = b') ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 2 →
      bp'.blkMeta1 P < bp'.M ∧ bp'.actCode (bp'.blkMeta1 P) ≠ 0 ∧
      bp'.actBlk (bp'.blkMeta1 P) = P) := by
  refine ⟨fun b' hb' hne => ?_, fun P hP ht2 => ?_⟩
  · rw [hM] at hb'; rw [hBf]
    by_cases he : b' = b
    · obtain rfl := he; rw [hab_b]; exact ⟨hP_lt, hbt_P, hm1_P⟩
    · rw [hac_ne b' he] at hne; rw [hab_ne b' he]
      obtain ⟨a1, a2, a3⟩ := hv.act_fwd b' hb' hne
      have hneP : bp.actBlk b' ≠ P_act := fun h => hP_ne2 (h ▸ a2)
      rw [hbt_ne _ hneP, hm1_2 _ a1 a2]; exact ⟨a1, a2, a3⟩
  · rw [hBf] at hP; rw [hM]
    by_cases hPe : P = P_act
    · obtain rfl := hPe; rw [hm1_P]; exact ⟨hb, hac_b, hab_b⟩
    · rw [hbt_ne P hPe] at ht2
      obtain ⟨a1, a2, a3⟩ := hv.act_bwd P hP ht2
      have hbm : bp.blkMeta1 P ≠ b := fun h => a2 (h ▸ hc0)
      rw [hm1_2 P hP ht2, hac_ne _ hbm, hab_ne _ hbm]; exact ⟨a1, a2, a3⟩

private theorem CoreValid.tailRing_inj_live {bp : BlockPoolState} (hv : bp.CoreValid)
    {b₁ k₁ b₂ k₂ : ℕ} (hb₁ : b₁ < bp.M) (hge₁ : bp.actCur b₁ ≤ k₁) (hlt₁ : k₁ < bp.r b₁)
    (hb₂ : b₂ < bp.M) (hge₂ : bp.actCur b₂ ≤ k₂) (hlt₂ : k₂ < bp.r b₂)
    (heq : bp.tailRing b₁ ((bp.head b₁ + k₁) % (6 * bp.K)) =
      bp.tailRing b₂ ((bp.head b₂ + k₂) % (6 * bp.K))) :
    b₁ = b₂ ∧ k₁ = k₂ := by
  have htf₁ := hv.tail_fwd b₁ hb₁ k₁ hge₁ hlt₁; dsimp only at htf₁
  have htf₂ := hv.tail_fwd b₂ hb₂ k₂ hge₂ hlt₂; dsimp only at htf₂
  have hb_eq : b₁ = b₂ := htf₁.2.2.2.2.1.symm.trans (heq ▸ htf₂.2.2.2.2.1)
  have hrk_eq := htf₁.2.2.2.2.2.symm.trans (heq ▸ htf₂.2.2.2.2.2)
  obtain rfl := hb_eq
  have h1 := mod_inj_of_range (Nat.le_add_right _ _)
    (Nat.add_lt_add_left (hlt₁.trans (hv.bkt_bounds b₁ hb₁).2.1) _) (Nat.le_add_right _ _)
    (Nat.add_lt_add_left (hlt₂.trans (hv.bkt_bounds b₁ hb₁).2.1) _) hrk_eq
  exact ⟨rfl, Nat.add_left_cancel h1⟩

private theorem promoteMid_actCur {bp₁ : BlockPoolState} {b : ℕ}
    (hc0 : bp₁.actCode b ≠ 0) (hcK : bp₁.actCode b < bp₁.K) :
    bp₁.actCur b = bp₁.actCode b - 1 ∧
    (promoteMidState bp₁ b).actCur b = bp₁.actCode b - 1 + 1 ∧
    (∀ b' ≠ b, (promoteMidState bp₁ b).actCur b' = bp₁.actCur b') := by
  refine ⟨by rw [actCur_of_val rfl, ite_eq_right hc0, ite_eq_left (by omega)],
    by rw [actCur_of_val (Function.update_self ..), ite_eq_right (by omega),
         ite_eq_left (by change bp₁.actCode b + 1 ≤ bp₁.K; omega)]; omega,
    fun b' hne => actCur_of_eq rfl (Function.update_of_ne hne ..)⟩

private theorem CoreValid.promote_mid_coreValid {bp₁ : BlockPoolState} (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hc0 : bp₁.actCode b ≠ 0) (hcK : bp₁.actCode b < bp₁.K)
    (hcur_r : bp₁.actCode b - 1 < bp₁.r b)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.actCode b - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.actCode b - 1)) :
    (promoteMidState bp₁ b).CoreValid := by
  set cur := bp₁.actCode b - 1
  set P_act := bp₁.actBlk b
  set bp' := promoteMidState bp₁ b
  obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hv₁.act_fwd b hb hc0
  obtain ⟨_, htb_P⟩ := hv₁.tb_fwd P_act hP_lt.le (Or.inr hP_tag)
  obtain ⟨hcur_eq, hac_b, hac_ne⟩ := promoteMid_actCur hc0 hcK
  obtain ⟨h1, h2, h3, _, _⟩ := hv₁.bkt_bounds b hb
  obtain ⟨hact_f, hact_b⟩ := hv₁.retag_act_same bp' hc0
    (by change Function.update bp₁.actCode b (bp₁.actCode b + 1) b ≠ 0
        rw [Function.update_self]; omega)
    rfl rfl rfl rfl rfl (fun b' hne => Function.update_of_ne hne ..)
  refine { hv₁ with
    bkt_bounds := hv₁.bkt_bounds_of_single_bkt bp' rfl rfl rfl
      ⟨h1, h2, h3,
        by change Function.update bp₁.actCode b (bp₁.actCode b + 1) b ≤ 2 * bp₁.K
           rw [Function.update_self]; omega,
        by rw [hac_b]; change cur + 1 ≤ bp₁.r b; omega⟩
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun b' hne => Function.update_of_ne hne ..)
    act_fwd := hact_f
    act_bwd := hact_b
    tail_fwd := fun b' hb' k hk_ge hk_lt => ?_
    tail_bwd := fun P hP off hoff hlt hor => ?_ }
  · have hk_ge₁ : bp₁.actCur b' ≤ k := by
      by_cases he : b' = b
      · obtain rfl := he; rw [hac_b] at hk_ge; rw [hcur_eq]; omega
      · rwa [hac_ne b' he] at hk_ge
    have htf := hv₁.tail_fwd b' hb' k hk_ge₁ hk_lt; dsimp only at htf
    refine ⟨htf.1, htf.2.1, htf.2.2.1, ?_, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
    rcases htf.2.2.2.1 with h0 | ⟨hPl, ht2, hge_o⟩
    · exact Or.inl h0
    · refine Or.inr ⟨hPl, ht2, ?_⟩
      set tIdx := bp₁.tailRing b' ((bp₁.head b' + k) % (6 * bp₁.K))
      set P := bp₁.tbPhysBlk (tIdx / bp₁.K)
      change bp'.actCur (bp₁.blkMeta1 P) ≤ tIdx % bp₁.K
      by_cases hbm : bp₁.blkMeta1 P = b
      · rw [hbm, hac_b]; rw [hbm, hcur_eq] at hge_o
        have hP_eq : P = P_act := (hv₁.act_bwd P hPl ht2).2.2.symm.trans (by rw [hbm])
        have hne_cur : tIdx % bp₁.K ≠ cur := fun hce => by
          have ht_eq : tIdx = bp₁.tailRing b ((bp₁.head b + cur) % (6 * bp₁.K)) := by
            rw [htr_cur, ← hce, ← hP_eq, htf.2.2.1, Nat.mul_comm, Nat.div_add_mod]
          obtain ⟨rfl, hk_eq⟩ := hv₁.tailRing_inj_live hb' hk_ge₁ hk_lt hb hcur_eq.le hcur_r ht_eq
          rw [hac_b] at hk_ge; omega
        omega
      · rwa [hac_ne _ hbm]
  · change off < bp₁.K at hoff
    have hor₁ : bp₁.blkTag P = 0 ∨ (bp₁.blkTag P = 2 ∧ bp₁.actCur (bp₁.blkMeta1 P) ≤ off) :=
      hor.imp id fun ⟨h2, hge⟩ => ⟨h2, by
        change bp'.actCur (bp₁.blkMeta1 P) ≤ off at hge
        by_cases hbm : bp₁.blkMeta1 P = b
        · rw [hbm, hac_b] at hge; rw [hbm, hcur_eq]; omega
        · rwa [hac_ne _ hbm] at hge⟩
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv₁.tail_bwd P hP off hoff hlt hor₁
    refine ⟨hbo, hrko, ?_, hlt', htr⟩
    set t := bp₁.blkMeta2 P * bp₁.K + off
    change bp'.actCur (bp₁.tailOwnerBkt t) ≤
      circOffset (6 * bp₁.K) (bp₁.head (bp₁.tailOwnerBkt t)) (bp₁.tailOwnerRing t)
    by_cases hbe : bp₁.tailOwnerBkt t = b
    · rw [hbe, hac_b]; rw [hbe, hcur_eq] at hge
      have hne : circOffset (6 * bp₁.K) (bp₁.head b) (bp₁.tailOwnerRing t) ≠ cur := fun hce => by
        have hrk_eq : bp₁.tailOwnerRing t = (bp₁.head b + cur) % (6 * bp₁.K) := by
          rw [← hce, add_circOffset_mod hrko]
        rw [hbe, hrk_eq, htr_cur] at htr
        have hoff_eq : off = cur := by
          have h1 := congrArg (· % bp₁.K) htr; dsimp only [t] at h1
          rw [Nat.mul_add_mod_of_lt (by omega : cur < bp₁.K), Nat.mul_add_mod_of_lt hoff] at h1
          exact h1.symm
        have hP_eq : P = P_act := by
          have h1 := congrArg (· / bp₁.K) htr; dsimp only [t] at h1
          rw [Nat.mul_add_div_of_lt _ (by omega : cur < bp₁.K),
            Nat.mul_add_div_of_lt _ hoff] at h1
          rw [← (hv₁.tb_fwd P hP (hor₁.imp id And.left)).2, ← h1, htb_P]
        rcases hor with ht0 | ⟨_, hge_o⟩
        · change bp₁.blkTag P = 0 at ht0; rw [hP_eq, hP_tag] at ht0; exact absurd ht0 (by decide)
        · change bp'.actCur (bp₁.blkMeta1 P) ≤ off at hge_o
          rw [hP_eq, hP_m1, hac_b, hoff_eq] at hge_o; omega
      omega
    · rwa [hac_ne _ hbe]

private theorem CoreValid.promoteCommit_setup {bp₁ : BlockPoolState} (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcK : bp₁.actCode b = bp₁.K) :
    bp₁.actCur b = bp₁.K - 1 ∧
    bp₁.actBlk b < bp₁.bFull ∧ bp₁.blkTag (bp₁.actBlk b) = 2 ∧
    bp₁.tbPhysBlk (bp₁.blkMeta2 (bp₁.actBlk b)) = bp₁.actBlk b ∧
    (promoteCommitState bp₁ b).actCur b = 0 ∧
    (∀ b' ≠ b, (promoteCommitState bp₁ b).actCur b' = bp₁.actCur b') := by
  have hK := hv₁.K_pos
  have hc0 : bp₁.actCode b ≠ 0 := by omega
  obtain ⟨hP_lt, hP_tag, _⟩ := hv₁.act_fwd b hb hc0
  obtain ⟨_, htb_P⟩ := hv₁.tb_fwd (bp₁.actBlk b) hP_lt.le (Or.inr hP_tag)
  exact ⟨by rw [actCur_of_val hcK, ite_eq_right (by omega), ite_eq_left le_rfl],
    hP_lt, hP_tag, htb_P,
    by rw [actCur_of_val (Function.update_self ..), ite_eq_left rfl],
    fun b' hne => actCur_of_eq rfl (Function.update_of_ne hne ..)⟩

private theorem CoreValid.promote_commit_tailInv {bp₁ : BlockPoolState} (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcK : bp₁.actCode b = bp₁.K) (hcur_r : bp₁.K - 1 < bp₁.r b)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.K - 1)) :
    TailInv (promoteCommitState bp₁ b) := by
  have hK := hv₁.K_pos
  set P_act := bp₁.actBlk b
  set bp' := promoteCommitState bp₁ b
  obtain ⟨_, hP_tag, hP_m1⟩ := hv₁.act_fwd b hb (by omega)
  obtain ⟨hcur_eq, _, _, htb_P, hac_b, hac_ne⟩ := hv₁.promoteCommit_setup hb hcK
  refine ⟨fun b' hb' k hge hlt => ?_, fun P hP off hoff hdom hor => ?_⟩
  · have hcall : ∃ k₀, bp₁.actCur b' ≤ k₀ ∧ k₀ < bp₁.r b' ∧
        (bp'.head b' + k) % (6 * bp₁.K) = (bp₁.head b' + k₀) % (6 * bp₁.K) ∧
        ¬(b' = b ∧ k₀ = bp₁.K - 1) := by
      by_cases he : b' = b
      · obtain rfl := he
        have hr' : bp'.r b' = bp₁.r b' - bp₁.K := Function.update_self ..
        have hhd' : bp'.head b' = (bp₁.head b' + bp₁.K) % (6 * bp₁.K) := Function.update_self ..
        rw [hr'] at hlt; rw [hhd', Nat.mod_add_mod, Nat.add_assoc]
        exact ⟨bp₁.K + k, by rw [hcur_eq]; omega, by omega, rfl, by omega⟩
      · have hr' : bp'.r b' = bp₁.r b' := Function.update_of_ne he ..
        have hhd' : bp'.head b' = bp₁.head b' := Function.update_of_ne he ..
        rw [hr'] at hlt; rw [hac_ne b' he] at hge; rw [hhd']
        exact ⟨k, hge, hlt, rfl, fun h => he h.1⟩
    obtain ⟨k₀, hge₀, hlt₀, hrk_eq, hnot_cur⟩ := hcall
    have htf := hv₁.tail_fwd b' hb' k₀ hge₀ hlt₀; dsimp only at htf
    set t := bp₁.tailRing b' ((bp₁.head b' + k₀) % (6 * bp₁.K))
    have hneP : bp₁.tbPhysBlk (t / bp₁.K) ≠ P_act := fun hPe => by
      rcases htf.2.2.2.1 with ⟨ht0, _⟩ | ⟨_, _, hgo⟩
      · rw [hPe, hP_tag] at ht0; exact absurd ht0 (by decide)
      · rw [hPe, hP_m1, hcur_eq] at hgo
        have hoff_e : t % bp₁.K = bp₁.K - 1 := by have := Nat.mod_lt t hK; omega
        have ht_e : t = bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) := by
          rw [htr_cur, ← hoff_e, ← hPe, htf.2.2.1, Nat.mul_comm, Nat.div_add_mod]
        exact hnot_cur (hv₁.tailRing_inj_live hb' hge₀ hlt₀ hb hcur_eq.le hcur_r ht_e)
    dsimp only
    rw [show bp'.M = bp₁.M from rfl, show bp'.K = bp₁.K from rfl,
      show bp'.bFull = bp₁.bFull from rfl, show bp'.rem = bp₁.rem from rfl,
      show bp'.tailRing = bp₁.tailRing from rfl, show bp'.tbPhysBlk = bp₁.tbPhysBlk from rfl,
      show bp'.tailOwnerBkt = bp₁.tailOwnerBkt from rfl,
      show bp'.tailOwnerRing = bp₁.tailOwnerRing from rfl, hrk_eq,
      show bp'.blkMeta2 _ = bp₁.blkMeta2 _ from Function.update_of_ne hneP ..]
    refine ⟨htf.1, htf.2.1, htf.2.2.1, ?_, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
    rcases htf.2.2.2.1 with ⟨ht0, hdom⟩ | ⟨hPl, ht2, hgo⟩
    · exact Or.inl ⟨(Function.update_of_ne hneP ..).trans ht0, hdom⟩
    · have hbm : bp₁.blkMeta1 (bp₁.tbPhysBlk (t / bp₁.K)) ≠ b :=
        fun h => hneP ((hv₁.act_bwd _ hPl ht2).2.2.symm.trans (by rw [h]))
      exact Or.inr ⟨hPl, (Function.update_of_ne hneP ..).trans ht2, by
        change bp'.actCur (bp₁.blkMeta1 _) ≤ _; rwa [hac_ne _ hbm]⟩
  · change off < bp₁.K at hoff
    have hneP : P ≠ P_act := fun h => by
      subst h; have htP : bp'.blkTag P_act = 1 := Function.update_self ..; omega
    have htagP : bp'.blkTag P = bp₁.blkTag P := Function.update_of_ne hneP ..
    have hor₁ : bp₁.blkTag P = 0 ∨ (bp₁.blkTag P = 2 ∧ bp₁.actCur (bp₁.blkMeta1 P) ≤ off) :=
      hor.imp (fun h0 => htagP.symm.trans h0) fun ⟨h2, hge⟩ => by
        rw [htagP] at h2
        have hPl : P < bp₁.bFull := by
          by_contra hg
          have hPe : P = bp₁.bFull := by change P ≤ bp₁.bFull at hP; omega
          rw [hPe, hv₁.blkTag_top] at h2; exact absurd h2 (by decide)
        have hbm : bp₁.blkMeta1 P ≠ b :=
          fun h => hneP ((hv₁.act_bwd P hPl h2).2.2.symm.trans (by rw [h]))
        change bp'.actCur (bp₁.blkMeta1 P) ≤ off at hge
        rw [hac_ne _ hbm] at hge; exact ⟨h2, hge⟩
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv₁.tail_bwd P hP off hoff hdom hor₁
    dsimp only
    rw [show bp'.M = bp₁.M from rfl, show bp'.K = bp₁.K from rfl,
      show bp'.blkMeta2 P = bp₁.blkMeta2 P from Function.update_of_ne hneP ..,
      show bp'.tailOwnerBkt = bp₁.tailOwnerBkt from rfl,
      show bp'.tailOwnerRing = bp₁.tailOwnerRing from rfl,
      show bp'.tailRing = bp₁.tailRing from rfl]
    set t := bp₁.blkMeta2 P * bp₁.K + off
    by_cases hbe : bp₁.tailOwnerBkt t = b
    · set k₀ := circOffset (6 * bp₁.K) (bp₁.head b) (bp₁.tailOwnerRing t)
      have hgeK : bp₁.K ≤ k₀ := by
        rw [hbe, hcur_eq] at hge
        have hne_c : k₀ ≠ bp₁.K - 1 := fun hce => by
          have hrk_e : bp₁.tailOwnerRing t = (bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K) := by
            rw [← hce, add_circOffset_mod hrko]
          rw [hbe, hrk_e, htr_cur] at htr
          have h1 := congrArg (· / bp₁.K) htr; dsimp only [t] at h1
          rw [Nat.mul_add_div_of_lt _ (by omega : bp₁.K - 1 < bp₁.K),
            Nat.mul_add_div_of_lt _ hoff] at h1
          exact hneP ((hv₁.tb_fwd P hP (hor₁.imp id And.left)).2.symm.trans (by rw [← h1, htb_P]))
        omega
      have hco := circOffset_add_shift (hd := bp₁.head b) (shift := bp₁.K) hrko
        (by have := (hv₁.bkt_bounds b hb).2.1; rw [hbe] at hlt'; omega : k₀ - bp₁.K < 6 * bp₁.K)
        (by rw [show bp₁.head b + bp₁.K + (k₀ - bp₁.K) = bp₁.head b + k₀ by omega]) rfl
      rw [hbe, hac_b,
        show bp'.head b = (bp₁.head b + bp₁.K) % (6 * bp₁.K) from Function.update_self ..,
        show bp'.r b = bp₁.r b - bp₁.K from Function.update_self .., hco]
      rw [hbe] at hlt'; exact ⟨hb, hrko, Nat.zero_le _, by omega, hbe ▸ htr⟩
    · rw [hac_ne _ hbe, show bp'.head _ = bp₁.head _ from Function.update_of_ne hbe ..,
        show bp'.r _ = bp₁.r _ from Function.update_of_ne hbe ..]
      exact ⟨hbo, hrko, hge, hlt', htr⟩

private theorem CoreValid.promote_commit_coreValid {bp₁ : BlockPoolState} (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcK : bp₁.actCode b = bp₁.K) (hcur_r : bp₁.K - 1 < bp₁.r b)
    (hq_lt : bp₁.q b < bp₁.maxSlabs)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.K - 1)) :
    (promoteCommitState bp₁ b).CoreValid := by
  have hK := hv₁.K_pos
  have hc0 : bp₁.actCode b ≠ 0 := by omega
  set P_act := bp₁.actBlk b; set vp := bp₁.q b; set bp' := promoteCommitState bp₁ b
  obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hv₁.act_fwd b hb hc0
  have hac_b : bp'.actCur b = 0 := by rw [actCur_of_val (Function.update_self ..), ite_eq_left rfl]
  have htag_P : bp'.blkTag P_act = 1 := Function.update_self ..
  have htag_ne : ∀ P ≠ P_act, bp'.blkTag P = bp₁.blkTag P :=
    fun P hne => Function.update_of_ne hne ..
  have hdom_tb : ∀ P, (P ≤ bp'.bFull ∧ (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2)) ↔
      (P ≤ bp₁.bFull ∧ (bp₁.blkTag P = 0 ∨ bp₁.blkTag P = 2) ∧ P ≠ P_act) := fun P => by
    by_cases hPe : P = P_act
    · subst hPe; simp [htag_P]
    · simp [htag_ne P hPe, hPe, show bp'.bFull = bp₁.bFull from rfl]
  obtain ⟨htb_f, hft_v, hft_i, hthw_s, hthw_m⟩ :=
    hv₁.freeTb_inv (bp' := bp') hP_lt.le (Or.inr hP_tag) rfl rfl rfl rfl rfl
      (fun P hP ht => Function.update_of_ne ((hdom_tb P).mp ⟨hP, ht⟩).2.2 ..) hdom_tb
  obtain ⟨hu_f, hu_b⟩ := hv₁.retag_preserves_unres bp' (P₀ := P_act) (by rw [hP_tag]; decide)
    (by rw [htag_P]; decide) rfl rfl rfl htag_ne (fun _ _ => rfl)
  obtain ⟨ha_f, ha_b⟩ := hv₁.retag_act_remove bp' hb hc0 rfl rfl rfl rfl (Function.update_self ..)
    (fun b' hne => Function.update_of_ne hne ..) (by rw [htag_P]; decide) htag_ne (fun _ _ => rfl)
  obtain ⟨hbt_lt, hbt_top⟩ :=
    hv₁.blkTag_lt_top_of_retag bp' hP_lt rfl (by rw [htag_P]; decide) htag_ne
  obtain ⟨htf, htb⟩ := hv₁.promote_commit_tailInv hb hcK hcur_r htr_cur
  obtain ⟨_, h2, _, _, _⟩ := hv₁.bkt_bounds b hb
  refine
    { M_pos := hv₁.M_pos, K_ge := hv₁.K_ge, blkTag_lt := hbt_lt, blkTag_top := hbt_top
      bkt_bounds := hv₁.bkt_bounds_of_single_bkt bp' rfl rfl rfl
        ⟨by change Function.update bp₁.q b (bp₁.q b + 1) b ≤ bp₁.maxSlabs
            rw [Function.update_self]; omega,
          by change Function.update bp₁.r b (bp₁.r b - bp₁.K) b < 6 * bp₁.K
             rw [Function.update_self]; omega,
          by change Function.update bp₁.head b _ b < 6 * bp₁.K
             rw [Function.update_self]; exact Nat.mod_lt _ (by omega),
          by change Function.update bp₁.actCode b 0 b ≤ 2 * bp₁.K
             rw [Function.update_self]; exact Nat.zero_le _,
          by rw [hac_b]; exact Nat.zero_le _⟩
        (fun b' hne => Function.update_of_ne hne ..) (fun b' hne => Function.update_of_ne hne ..)
        (fun b' hne => Function.update_of_ne hne ..) (fun b' hne => Function.update_of_ne hne ..)
      unres_fwd := hu_f, unres_bwd := hu_b, act_fwd := ha_f, act_bwd := ha_b
      tb_fwd := htb_f, freeTb_valid := hft_v, freeTb_inj := hft_i
      tbHighWater_supply := hthw_s, tbHighWater_le_max := hthw_m
      topSwap_act_le := hv₁.topSwap_act_le
      topSwap_valid := hv₁.retag_preserves_topSwap bp' (P₀ := P_act) (by rw [hP_tag]; decide)
        rfl rfl rfl rfl rfl rfl htag_ne
      slab_fwd := fun b' hb' v hv_lt => ?_, slab_bwd := fun P hP ht1 => ?_
      tail_fwd := htf, tail_bwd := htb }
  · dsimp only [bp', promoteCommitState, freeTb] at hv_lt ⊢
    by_cases hpair : b' = b ∧ v = vp
    · obtain ⟨rfl, rfl⟩ := hpair
      rw [Function.update_self, Function.update_self, Function.update_self, Function.update_self]
      exact ⟨hP_lt, rfl, hP_m1, rfl⟩
    · rw [Function.update_update_apply_of_ne hpair]
      have hv_lt₁ : v < bp₁.q b' := by
        by_cases he : b' = b
        · obtain rfl := he; rw [Function.update_self] at hv_lt; omega
        · rwa [Function.update_of_ne he] at hv_lt
      obtain ⟨a1, a2, a3, a4⟩ := hv₁.slab_fwd b' hb' v hv_lt₁
      have hne : bp₁.slabOf b' v ≠ P_act :=
        fun h => by rw [h, hP_tag] at a2; exact absurd a2 (by decide)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact ⟨a1, a2, a3, a4⟩
  · dsimp only [bp', promoteCommitState, freeTb] at ht1 ⊢
    by_cases hPe : P = P_act
    · obtain rfl := hPe
      rw [Function.update_self, hP_m1, Function.update_self, Function.update_self,
        Function.update_self]
      exact ⟨hb, by omega, rfl⟩
    · rw [Function.update_of_ne hPe] at ht1 ⊢
      obtain ⟨a1, a2, a3⟩ := hv₁.slab_bwd P hP ht1
      rw [Function.update_update_apply_of_ne (fun ⟨hm1, _⟩ => by rw [hm1] at a2; omega)]
      refine ⟨a1, ?_, a3⟩
      by_cases he : bp₁.blkMeta1 P = b
      · rw [he, Function.update_self]; rw [he] at a2; omega
      · rw [Function.update_of_ne he]; exact a2

private theorem CoreValid.promote_commit_toPhys {bp₁ : BlockPoolState} (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcK : bp₁.actCode b = bp₁.K) (hcur_r : bp₁.K - 1 < bp₁.r b)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.K - 1)) :
    (∀ b', (promoteCommitState bp₁ b).bktCount b' = bp₁.bktCount b') ∧
    (∀ b' < bp₁.M, ∀ loc' < bp₁.bktCount b',
      (promoteCommitState bp₁ b).toPhys b' loc' = bp₁.toPhys b' loc') := by
  have hK := hv₁.K_pos
  set P_act := bp₁.actBlk b
  set vp := bp₁.q b
  set bp' := promoteCommitState bp₁ b
  obtain ⟨hcur_eq, _, _, htb_P, hac_b, hac_ne⟩ := hv₁.promoteCommit_setup hb hcK
  have heff' : ∀ P o, bp'.effBlk P o = bp₁.effBlk P o := fun _ _ => rfl
  have hpot' : ∀ t, bp'.physOfTail t = bp₁.physOfTail t := fun _ => rfl
  refine ⟨fun b' => ?_, fun b' _ loc' _ => ?_⟩
  · unfold bktCount; dsimp only [bp', promoteCommitState, freeTb]
    by_cases he : b' = b
    · obtain rfl := he
      rw [Function.update_self, Function.update_self, Nat.add_one_mul]; omega
    · rw [Function.update_of_ne he, Function.update_of_ne he]
  · unfold toPhys; dsimp only
    rw [heff', hpot']
    by_cases he : b' = b
    · obtain rfl := he; rw [hac_b, hcur_eq]
      rw [show bp'.q b' = vp + 1 from Function.update_self ..,
        show bp'.head b' = (bp₁.head b' + bp₁.K) % (6 * bp₁.K) from Function.update_self ..,
        show bp'.K = bp₁.K from rfl, show bp'.tailRing = bp₁.tailRing from rfl]
      have hsl_eq : ∀ v, bp'.slabOf b' v = if v = vp then P_act else bp₁.slabOf b' v := fun v => by
        dsimp only [bp', promoteCommitState, freeTb]
        rw [Function.update_self, Function.update_apply]
      by_cases h1 : loc' < vp * bp₁.K
      · have h2 : loc' < (vp + 1) * bp₁.K := by rw [Nat.add_one_mul]; omega
        have hdv : loc' / bp₁.K < vp := (Nat.div_lt_iff_lt_mul hK).mpr h1
        rw [ite_eq_left h2, ite_eq_left h1, hsl_eq, ite_eq_right (ne_of_lt hdv)]
      · by_cases h2 : loc' < (vp + 1) * bp₁.K
        · obtain ⟨hdv, hmd⟩ := div_mod_of_between (Nat.le_of_not_lt h1) h2
          rw [ite_eq_left h2, ite_eq_right h1, hsl_eq, ite_eq_left hdv, hmd]
          set k := loc' - vp * bp₁.K
          by_cases hk : k < bp₁.K - 1
          · rw [ite_eq_left hk]
          · have hk_eq : k = bp₁.K - 1 := by rw [Nat.add_one_mul] at h2; dsimp only [k]; omega
            rw [ite_eq_right hk, hk_eq, htr_cur]; unfold physOfTail
            rw [Nat.mul_add_div_of_lt _ (by omega : bp₁.K - 1 < bp₁.K),
              Nat.mul_add_mod_of_lt (by omega : bp₁.K - 1 < bp₁.K), htb_P]
        · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (Nat.not_lt_zero _),
            ite_eq_right (by dsimp only [vp] at h2; rw [Nat.add_one_mul] at h2; omega),
            Nat.mod_add_mod, Nat.add_assoc,
            show bp₁.K + (loc' - (vp + 1) * bp₁.K) = loc' - bp₁.q b' * bp₁.K by
              dsimp only [vp] at h2 ⊢; rw [Nat.add_one_mul] at h2 ⊢; omega]
    · rw [hac_ne b' he, show bp'.q b' = bp₁.q b' from Function.update_of_ne he ..,
        show bp'.head b' = bp₁.head b' from Function.update_of_ne he ..,
        show bp'.slabOf b' = bp₁.slabOf b' from Function.update_of_ne he ..,
        show bp'.K = bp₁.K from rfl, show bp'.actBlk = bp₁.actBlk from rfl,
        show bp'.tailRing = bp₁.tailRing from rfl]
      rfl

private theorem CoreValid.demote_step_setup {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b) :
    bp.r b < 6 * bp.K ∧ bp.actBlk b < bp.bFull ∧ bp.blkTag (bp.actBlk b) = 2 ∧
    bp.blkMeta1 (bp.actBlk b) = b ∧ bp.blkMeta2 (bp.actBlk b) < bp.tbHighWater ∧
    bp.tbPhysBlk (bp.blkMeta2 (bp.actBlk b)) = bp.actBlk b ∧
    bp.actCur b = bp.actCode b - bp.K ∧
    bp.actCode b - bp.K - 1 < bp.K ∧ bp.actCode b - bp.K - 1 < bp.r b := by
  obtain ⟨_, hr_lt, _, hc_le, hcur_le_r⟩ := hv.bkt_bounds b hb
  have hc0 : bp.actCode b ≠ 0 := by omega
  obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hv.act_fwd b hb hc0
  obtain ⟨htb_lt, htb_P⟩ := hv.tb_fwd (bp.actBlk b) hP_lt.le (Or.inr hP_tag)
  have hcur_eq : bp.actCur b = bp.actCode b - bp.K := by
    rw [actCur_of_val rfl, ite_eq_right hc0, ite_eq_right (not_le.mpr hc_gt)]
  exact ⟨hr_lt, hP_lt, hP_tag, hP_m1, htb_lt, htb_P, hcur_eq, by omega,
    by rw [hcur_eq] at hcur_le_r; omega⟩

private theorem CoreValid.demote_tail_fwd {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b)
    (hM : bp'.M = bp.M) (hK' : bp'.K = bp.K) (hBf : bp'.bFull = bp.bFull)
    (hrem : bp'.rem = bp.rem) (hr : bp'.r = bp.r) (hhd : bp'.head = bp.head)
    (hm2 : bp'.blkMeta2 = bp.blkMeta2) (htb : bp'.tbPhysBlk = bp.tbPhysBlk)
    (htr : bp'.tailRing = (demoteStepBase bp b).tailRing)
    (hob : bp'.tailOwnerBkt = (demoteStepBase bp b).tailOwnerBkt)
    (hor : bp'.tailOwnerRing = (demoteStepBase bp b).tailOwnerRing)
    (hac_b : bp'.actCur b = bp.actCode b - bp.K - 1)
    (hac_ne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b')
    (htag_ne : ∀ P ≠ bp.actBlk b, bp'.blkTag P = bp.blkTag P)
    (hm1_ne : ∀ P ≠ bp.actBlk b, bp'.blkMeta1 P = bp.blkMeta1 P)
    (hP_ok : bp'.blkTag (bp.actBlk b) = 0 ∨
      (bp'.blkTag (bp.actBlk b) = 2 ∧ bp'.blkMeta1 (bp.actBlk b) = b)) :
    TailFwdInv bp' := by
  obtain ⟨hr_lt, hP_lt, hP_tag, hP_m1, htb_lt, htb_P, hcur_eq, hcur'_K, hcur'_r⟩ :=
    hv.demote_step_setup hb hc_gt
  set cur' := bp.actCode b - bp.K - 1
  set P_act := bp.actBlk b
  set rk := (bp.head b + cur') % (6 * bp.K)
  set tIdx := bp.blkMeta2 P_act * bp.K + cur'
  have hP_cond : ∀ off, cur' ≤ off →
      (bp'.blkTag P_act = 0 ∧ (P_act < bp.bFull ∨ off < bp.rem)) ∨
        (P_act < bp.bFull ∧ bp'.blkTag P_act = 2 ∧ bp'.actCur (bp'.blkMeta1 P_act) ≤ off) :=
    fun off ho => hP_ok.elim (fun h0 => Or.inl ⟨h0, Or.inl hP_lt⟩)
      (fun ⟨h2, hm⟩ => Or.inr ⟨hP_lt, h2, by rw [hm, hac_b]; exact ho⟩)
  intro b' hb' k hge hlt
  rw [hM] at hb'; rw [hr] at hlt; dsimp only
  rw [hM, hK', hBf, hrem, hhd, hm2, htb, htr, hob, hor]; dsimp only [demoteStepBase]
  by_cases hnew : b' = b ∧ k = cur'
  · obtain ⟨rfl, rfl⟩ := hnew
    rw [Function.update_self, Function.update_self, Nat.mul_add_div_of_lt _ hcur'_K,
      Nat.mul_add_mod_of_lt hcur'_K, htb_P, Function.update_self, Function.update_self]
    have ht_lt : tIdx < 8 * bp.M * bp.K := by
      dsimp only [tIdx]; rw [Nat.mul_comm (bp.blkMeta2 P_act)]
      exact Nat.mul_add_lt_mul_of_lt_of_lt (htb_lt.trans_le hv.tbHighWater_le_max) hcur'_K
    exact ⟨ht_lt, hP_lt.le, rfl, hP_cond cur' le_rfl, rfl, rfl⟩
  · have hge₁ : bp.actCur b' ≤ k := by
      by_cases he : b' = b
      · obtain rfl := he; rw [hac_b] at hge; rw [hcur_eq]; omega
      · rwa [hac_ne b' he] at hge
    have hne_pair : ¬(b' = b ∧ (bp.head b' + k) % (6 * bp.K) = rk) := fun ⟨he, hrke⟩ => by
      obtain rfl := he
      have h1 := mod_inj_of_range (Nat.le_add_right _ _) (Nat.add_lt_add_left (hlt.trans hr_lt) _)
        (Nat.le_add_right _ _) (Nat.add_lt_add_left (hcur'_r.trans hr_lt) _) hrke
      rw [hcur_eq] at hge₁; omega
    rw [Function.update_update_apply_of_ne hne_pair]
    have htf := hv.tail_fwd b' hb' k hge₁ hlt; dsimp only at htf
    set ti := bp.tailRing b' ((bp.head b' + k) % (6 * bp.K))
    have hne_t : ti ≠ tIdx := fun heq => by
      rw [heq, Nat.mul_add_div_of_lt _ hcur'_K, Nat.mul_add_mod_of_lt hcur'_K, htb_P] at htf
      rcases htf.2.2.2.1 with ⟨ht0, _⟩ | ⟨_, _, hgo⟩
      · rw [hP_tag] at ht0; exact absurd ht0 (by decide)
      · rw [hP_m1, hcur_eq] at hgo; omega
    rw [Function.update_of_ne hne_t, Function.update_of_ne hne_t]
    refine ⟨htf.1, htf.2.1, htf.2.2.1, ?_, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
    set P := bp.tbPhysBlk (ti / bp.K)
    by_cases hPe : P = P_act
    · rw [hPe]; rcases htf.2.2.2.1 with ⟨ht0, _⟩ | ⟨_, _, hgo⟩
      · rw [hPe, hP_tag] at ht0; exact absurd ht0 (by decide)
      · rw [hPe, hP_m1, hcur_eq] at hgo; exact hP_cond _ (by omega)
    · rw [htag_ne P hPe, hm1_ne P hPe]
      exact htf.2.2.2.1.imp id fun ⟨hPl, ht2, hgo⟩ => ⟨hPl, ht2, by
        have hbm : bp.blkMeta1 P ≠ b :=
          fun h => hPe ((hv.act_bwd P hPl ht2).2.2.symm.trans (by rw [h]))
        rwa [hac_ne _ hbm]⟩

private theorem CoreValid.demote_tail_bwd {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b)
    (hM : bp'.M = bp.M) (hK' : bp'.K = bp.K) (hBf : bp'.bFull = bp.bFull)
    (hrem : bp'.rem = bp.rem) (hr : bp'.r = bp.r) (hhd : bp'.head = bp.head)
    (hm2 : bp'.blkMeta2 = bp.blkMeta2)
    (htr : bp'.tailRing = (demoteStepBase bp b).tailRing)
    (hob : bp'.tailOwnerBkt = (demoteStepBase bp b).tailOwnerBkt)
    (hor : bp'.tailOwnerRing = (demoteStepBase bp b).tailOwnerRing)
    (hac_b : bp'.actCur b = bp.actCode b - bp.K - 1)
    (hac_ne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b')
    (htag_ne : ∀ P ≠ bp.actBlk b, bp'.blkTag P = bp.blkTag P)
    (hm1_ne : ∀ P ≠ bp.actBlk b, bp'.blkMeta1 P = bp.blkMeta1 P)
    (hP_ok : (bp'.blkTag (bp.actBlk b) = 0 ∧ bp.actCode b - bp.K - 1 = 0) ∨
      (bp'.blkTag (bp.actBlk b) = 2 ∧ bp'.blkMeta1 (bp.actBlk b) = b)) :
    TailBwdInv bp' := by
  have hK := hv.K_pos
  obtain ⟨hr_lt, hP_lt, hP_tag, hP_m1, _, htb_P, hcur_eq, hcur'_K, hcur'_r⟩ :=
    hv.demote_step_setup hb hc_gt
  set cur' := bp.actCode b - bp.K - 1
  set P_act := bp.actBlk b
  set rk := (bp.head b + cur') % (6 * bp.K)
  set tIdx := bp.blkMeta2 P_act * bp.K + cur'
  intro P hP off hoff hdom hor'
  rw [hBf] at hP; rw [hK'] at hoff; rw [hBf, hrem] at hdom; dsimp only
  rw [hM, hK', hr, hhd, hm2, htr, hob, hor]; dsimp only [demoteStepBase]
  by_cases hnew : P = P_act ∧ off = cur'
  · obtain ⟨rfl, rfl⟩ := hnew
    rw [Function.update_self, Function.update_self, Function.update_self, Function.update_self,
      circOffset_add_mod (hcur'_r.trans hr_lt), hac_b]
    exact ⟨hb, Nat.mod_lt _ (by omega), le_rfl, hcur'_r, rfl⟩
  · have hne_t : bp.blkMeta2 P * bp.K + off ≠ tIdx := fun heq => by
      have ho_eq : off = cur' := by
        have := congrArg (· % bp.K) heq
        rwa [Nat.mul_add_mod_of_lt hoff, Nat.mul_add_mod_of_lt hcur'_K] at this
      have hP_eq : P = P_act := by
        have h1 := congrArg (· / bp.K) heq
        rw [Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_div_of_lt _ hcur'_K] at h1
        have ht02 : bp.blkTag P = 0 ∨ bp.blkTag P = 2 := by
          by_cases hPe : P = P_act
          · exact hPe ▸ Or.inr hP_tag
          · rw [htag_ne P hPe] at hor'; exact hor'.imp id And.left
        exact (hv.tb_fwd P hP ht02).2.symm.trans (by rw [h1, htb_P])
      exact hnew ⟨hP_eq, ho_eq⟩
    have hor₁ : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off) := by
      by_cases hPe : P = P_act
      · obtain rfl := hPe; refine Or.inr ⟨hP_tag, ?_⟩; rw [hP_m1, hcur_eq]
        have ho_ne : off ≠ cur' := fun h => hnew ⟨rfl, h⟩
        rcases hP_ok with ⟨_, _⟩ | ⟨h2, hm⟩
        · omega
        · rcases hor' with h0 | ⟨_, hgo⟩
          · rw [h2] at h0; exact absurd h0 (by decide)
          · rw [hm, hac_b] at hgo; omega
      · rw [htag_ne P hPe, hm1_ne P hPe] at hor'
        exact hor'.imp id fun ⟨h2, hgo⟩ => ⟨h2, by
          have hPl : P < bp.bFull := by
            by_contra hg
            rw [show P = bp.bFull by omega, hv.blkTag_top] at h2; exact absurd h2 (by decide)
          have hbm : bp.blkMeta1 P ≠ b :=
            fun h => hPe ((hv.act_bwd P hPl h2).2.2.symm.trans (by rw [h]))
          rwa [hac_ne _ hbm] at hgo⟩
    obtain ⟨hbo, hrko, hge, hlt', htro⟩ := hv.tail_bwd P hP off hoff hdom hor₁
    have hne_pair : ¬(bp.tailOwnerBkt (bp.blkMeta2 P * bp.K + off) = b ∧
        bp.tailOwnerRing (bp.blkMeta2 P * bp.K + off) = rk) := fun ⟨he, hrke⟩ => by
      rw [he, hrke, circOffset_add_mod (hcur'_r.trans hr_lt), hcur_eq] at hge; omega
    rw [Function.update_of_ne hne_t, Function.update_of_ne hne_t,
      Function.update_update_apply_of_ne hne_pair]
    refine ⟨hbo, hrko, ?_, hlt', htro⟩
    by_cases hbe : bp.tailOwnerBkt (bp.blkMeta2 P * bp.K + off) = b
    · rw [hbe, hac_b]; rw [hbe, hcur_eq] at hge; omega
    · rwa [hac_ne _ hbe]

private theorem CoreValid.demote_toPhys {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b)
    (hK' : bp'.K = bp.K) (hq : bp'.q = bp.q) (hhd : bp'.head = bp.head)
    (hab : bp'.actBlk = bp.actBlk) (hsl : bp'.slabOf = bp.slabOf)
    (htb : bp'.tbPhysBlk = bp.tbPhysBlk)
    (htr : bp'.tailRing = (demoteStepBase bp b).tailRing)
    (htsa : bp'.topSwapAct = bp.topSwapAct) (htss : bp'.topSwapSrc = bp.topSwapSrc)
    (htsd : bp'.topSwapDst = bp.topSwapDst) (htsc : bp'.topSwapCur = bp.topSwapCur)
    (hac_b : bp'.actCur b = bp.actCode b - bp.K - 1)
    (hac_ne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b') :
    ∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp'.toPhys b' loc' = bp.toPhys b' loc' := by
  obtain ⟨_, hr_lt, _, hc_le, hcur_le_r⟩ := hv.bkt_bounds b hb
  have hc0 : bp.actCode b ≠ 0 := by omega
  obtain ⟨hP_lt, hP_tag, _⟩ := hv.act_fwd b hb hc0
  obtain ⟨_, htb_P⟩ := hv.tb_fwd (bp.actBlk b) hP_lt.le (Or.inr hP_tag)
  set cur := bp.actCode b - bp.K
  set cur' := cur - 1
  have hcur_eq : bp.actCur b = cur := by
    rw [actCur_of_val rfl, ite_eq_right hc0, ite_eq_right (not_le.mpr hc_gt)]
  have hcur'_K : cur' < bp.K := by omega
  have hcur'_r : cur' < bp.r b := by rw [hcur_eq] at hcur_le_r; omega
  have heff' : ∀ P o, bp'.effBlk P o = bp.effBlk P o := fun P o => by
    unfold effBlk; rw [htsa, htsc, htss, htsd]
  have hpot' : ∀ t, bp'.physOfTail t = bp.physOfTail t := fun t => by
    unfold physOfTail; rw [htb, hK', heff']
  intro b' _ loc' hloc'
  unfold toPhys; dsimp only; rw [hq, hK', hsl, hab, hhd, htr, heff', hpot']
  dsimp only [demoteStepBase]
  by_cases hslab : loc' < bp.q b' * bp.K
  · rw [ite_eq_left hslab, ite_eq_left hslab]
  · rw [ite_eq_right hslab, ite_eq_right hslab]
    set k := loc' - bp.q b' * bp.K
    by_cases hbe : b' = b
    · obtain rfl := hbe; rw [hac_b, hcur_eq]
      by_cases hk1 : k < cur'
      · rw [ite_eq_left hk1, ite_eq_left (by omega : k < cur), heff']
      · by_cases hk2 : k = cur'
        · rw [hk2, ite_eq_right (by omega), ite_eq_left (by omega : cur' < cur),
            Function.update_self, Function.update_self]
          unfold physOfTail
          rw [Nat.mul_add_div_of_lt _ hcur'_K, Nat.mul_add_mod_of_lt hcur'_K, htb_P]
        · have hne : (bp.head b' + k) % (6 * bp.K) ≠ (bp.head b' + cur') % (6 * bp.K) :=
            fun he => by
              have hk_r : k < bp.r b' := by unfold bktCount at hloc'; omega
              have h1 := mod_inj_of_range (Nat.le_add_right _ _)
                (Nat.add_lt_add_left (hk_r.trans hr_lt) _) (Nat.le_add_right _ _)
                (Nat.add_lt_add_left (hcur'_r.trans hr_lt) _) he
              omega
          rw [ite_eq_right hk1, ite_eq_right (by omega : ¬(k < cur)),
            Function.update_update_apply_of_ne (fun h => hne h.2)]
    · rw [hac_ne b' hbe]
      by_cases hact : k < bp.actCur b'
      · rw [ite_eq_left hact, ite_eq_left hact, heff']
      · rw [ite_eq_right hact, ite_eq_right hact,
          Function.update_update_apply_of_ne (fun h => hbe h.1)]

private theorem CoreValid.demote_step_spec {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b) :
    let (bp', osw) := bp.actStepOne b
    bp'.CoreValid ∧ bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    osw = none ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp'.toPhys b' loc' = bp.toPhys b' loc') := by
  have hc0 : bp.actCode b ≠ 0 := by omega
  set P_act := bp.actBlk b
  obtain ⟨a1, a2, a3, hc_le, hcur_le_r⟩ := hv.bkt_bounds b hb
  obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hv.act_fwd b hb hc0
  unfold actStepOne; rw [ite_eq_right hc0, ite_eq_right (not_le.mpr hc_gt)]; dsimp only
  by_cases h1 : 1 < bp.actCode b - bp.K
  · rw [ite_eq_left h1]; dsimp only
    set bp' : BlockPoolState :=
      { demoteStepBase bp b with
        actCode := Function.update (demoteStepBase bp b).actCode b (bp.actCode b - 1) }
    have hac_b : bp'.actCur b = bp.actCode b - bp.K - 1 := by
      rw [actCur_of_val (Function.update_self ..), show bp'.K = bp.K from rfl,
        ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    have hac_ne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b' := fun b' hne =>
      actCur_of_eq rfl (Function.update_of_ne hne ..)
    obtain ⟨ha_f, ha_b⟩ := hv.retag_act_same bp' hc0
      (by change Function.update bp.actCode b (bp.actCode b - 1) b ≠ 0
          rw [Function.update_self]; omega)
      rfl rfl rfl rfl rfl (fun b' hne => Function.update_of_ne hne ..)
    have hce : bp.actCur b = bp.actCode b - bp.K := by
      rw [actCur_of_val rfl, ite_eq_right hc0, ite_eq_right (not_le.mpr hc_gt)]
    refine ⟨{ hv with
      bkt_bounds := hv.bkt_bounds_of_single_bkt bp' rfl rfl rfl
        ⟨a1, a2, a3,
          by change Function.update bp.actCode b (bp.actCode b - 1) b ≤ 2 * bp.K
             rw [Function.update_self]; omega,
          by rw [hac_b]; change bp.actCode b - bp.K - 1 ≤ bp.r b; rw [hce] at hcur_le_r; omega⟩
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun b' hne => Function.update_of_ne hne ..)
      act_fwd := ha_f, act_bwd := ha_b
      tail_fwd := hv.demote_tail_fwd hb hc_gt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hac_b hac_ne (fun _ _ => rfl) (fun _ _ => rfl) (Or.inr ⟨hP_tag, hP_m1⟩)
      tail_bwd := hv.demote_tail_bwd hb hc_gt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hac_b hac_ne (fun _ _ => rfl) (fun _ _ => rfl) (Or.inr ⟨hP_tag, hP_m1⟩) },
      rfl, fun _ => rfl, rfl,
      hv.demote_toPhys hb hc_gt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hac_b hac_ne⟩
  · rw [ite_eq_right h1]; dsimp only
    have hsub0 : bp.actCode b - bp.K - 1 = 0 := by omega
    change P_act < bp.bFull at hP_lt
    change bp.blkTag P_act = 2 at hP_tag
    set bp₁ := demoteStepBase bp b
    set bp' : BlockPoolState :=
      { bp₁.unresPush P_act with actCode := Function.update (bp₁.unresPush P_act).actCode b 0 }
    have hac_b : bp'.actCur b = bp.actCode b - bp.K - 1 := by
      rw [actCur_of_val (Function.update_self ..), ite_eq_left rfl, hsub0]
    have hac_ne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b' := fun b' hne =>
      actCur_of_eq rfl (Function.update_of_ne hne ..)
    have htag_P : bp'.blkTag P_act = 0 := Function.update_self ..
    have htag_ne : ∀ P ≠ P_act, bp'.blkTag P = bp.blkTag P :=
      fun P hne => Function.update_of_ne hne ..
    have hm1_ne : ∀ P ≠ P_act, bp'.blkMeta1 P = bp.blkMeta1 P :=
      fun P hne => Function.update_of_ne hne ..
    have hdom_u : ∀ P, (P < bp'.bFull ∧ bp'.blkTag P = 0) ↔
        ((P < bp.bFull ∧ bp.blkTag P = 0) ∨ P = P_act) := fun P => by
      by_cases hPe : P = P_act
      · subst hPe; simp [htag_P, show bp'.bFull = bp.bFull from rfl, hP_lt]
      · simp [htag_ne P hPe, hPe, show bp'.bFull = bp.bFull from rfl]
    obtain ⟨hu_f, hu_b⟩ := hv.unresPush_unres (bp' := bp') (P_add := P_act)
      (fun h => by rw [hP_tag] at h; exact absurd h.2 (by decide)) rfl rfl (fun _ _ _ => rfl) hdom_u
    obtain ⟨hs_f, hs_b⟩ := hv.retag_preserves_slab bp' (P₀ := P_act) (by omega)
      (by rw [htag_P]; decide) rfl rfl rfl rfl rfl htag_ne
      (fun P _ ht1 => hm1_ne P (fun h => by rw [h, hP_tag] at ht1; omega))
    obtain ⟨ha_f, ha_b⟩ := hv.retag_act_remove bp' hb hc0 rfl rfl rfl rfl (Function.update_self ..)
      (fun b' hne => Function.update_of_ne hne ..) (by rw [htag_P]; decide) htag_ne hm1_ne
    obtain ⟨htb_f, hft_v, hft_i, hthw_s, hthw_m⟩ := hv.tb_inv_of_same_tag02 (bp' := bp')
      rfl rfl rfl rfl rfl rfl rfl fun P _ => by
        by_cases hPe : P = P_act
        · subst hPe; simp [htag_P, hP_tag]
        · simp [htag_ne P hPe]
    obtain ⟨hbt_lt, hbt_top⟩ :=
      hv.blkTag_lt_top_of_retag bp' hP_lt rfl (by rw [htag_P]; decide) htag_ne
    refine ⟨
      { M_pos := hv.M_pos, K_ge := hv.K_ge, blkTag_lt := hbt_lt, blkTag_top := hbt_top
        bkt_bounds := hv.bkt_bounds_of_single_bkt bp' rfl rfl rfl
          ⟨a1, a2, a3, by change Function.update bp.actCode b 0 b ≤ 2 * bp.K
                          rw [Function.update_self]; exact Nat.zero_le _,
            by rw [hac_b, hsub0]; exact Nat.zero_le _⟩
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun b' hne => Function.update_of_ne hne ..)
        unres_fwd := hu_f, unres_bwd := hu_b, slab_fwd := hs_f, slab_bwd := hs_b
        act_fwd := ha_f, act_bwd := ha_b, tb_fwd := htb_f, freeTb_valid := hft_v
        freeTb_inj := hft_i, tbHighWater_supply := hthw_s, tbHighWater_le_max := hthw_m
        topSwap_act_le := hv.topSwap_act_le
        topSwap_valid := hv.retag_preserves_topSwap bp' (P₀ := P_act) (by omega)
          rfl rfl rfl rfl rfl rfl htag_ne
        tail_fwd := hv.demote_tail_fwd hb hc_gt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          hac_b hac_ne htag_ne hm1_ne (Or.inl htag_P)
        tail_bwd := hv.demote_tail_bwd hb hc_gt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          hac_b hac_ne htag_ne hm1_ne (Or.inl ⟨htag_P, hsub0⟩) },
      rfl, fun _ => rfl, rfl,
      hv.demote_toPhys hb hc_gt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hac_b hac_ne⟩

private theorem CoreValid.promote_step_spec {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ bp.K)
    (hprom_q : bp.actCode b = bp.K → bp.q b < bp.maxSlabs) :
    let (bp', osw) := bp.actStepOne b
    bp'.CoreValid ∧ bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  unfold actStepOne; rw [ite_eq_right hc0, ite_eq_left hcK]
  set cur := bp.actCode b - 1
  have hcur_eq : bp.actCur b = cur := by
    rw [actCur_of_val rfl, ite_eq_right hc0, ite_eq_left hcK]
  by_cases hr_le : bp.r b ≤ cur
  · rw [ite_eq_left hr_le]
    exact ⟨hv, rfl, fun _ => rfl, fun _ h => by simp at h, fun _ _ _ _ _ => rfl⟩
  · rw [ite_eq_right hr_le]; dsimp only
    have hcur_r : cur < bp.r b := Nat.lt_of_not_le hr_le
    obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hv.act_fwd b hb hc0
    set t_cur := bp.tailRing b ((bp.head b + cur) % (6 * bp.K))
    set t_act := bp.blkMeta2 (bp.actBlk b) * bp.K + cur
    have hl_cur : bp.LiveTail t_cur := ⟨b, hb, cur, hcur_eq.le, hcur_r, rfl⟩
    have hl_act : bp.LiveTail t_act := by
      obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv.tail_bwd (bp.actBlk b) hP_lt.le cur (by omega)
        (Or.inl hP_lt) (Or.inr ⟨hP_tag, by rw [hP_m1, hcur_eq]⟩)
      exact ⟨_, hbo, _, hge, hlt', by rwa [add_circOffset_mod hrko]⟩
    obtain ⟨hv₁, htr_live, _, _⟩ := hv.swapTailCoords_coreValid hl_cur hl_act
    have hsw_spec := hv.swapTailCoords_spec hl_cur hl_act
    have huf := bp.swapTailCoords_unchanged t_cur t_act
    rcases hsw : bp.swapTailCoords t_cur t_act with ⟨bp₁, osw⟩
    rw [hsw] at hv₁ htr_live hsw_spec huf
    obtain ⟨_, hsw_lt, harr₁⟩ := hsw_spec
    obtain ⟨hM₁, hK₁, hms₁, hn₁, hq₁, hr₁, hhd₁, hac₁, hab₁, _, _, _, hm2₁, _⟩ := huf
    have htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.actCode b - 1)) % (6 * bp₁.K)) =
        bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.actCode b - 1) := by
      rw [hhd₁, hac₁, hK₁, hm2₁, hab₁]
      simpa only [t_cur, Equiv.swap_apply_left] using htr_live b hb cur hcur_eq.le hcur_r
    have hbc₁ : ∀ b', bp₁.bktCount b' = bp.bktCount b' := fun b' => by
      unfold bktCount; rw [hq₁, hK₁, hr₁]
    by_cases hmid : cur + 1 < bp.K
    · rw [ite_eq_left hmid]; dsimp only
      have hc0₁ : bp₁.actCode b ≠ 0 := hac₁.symm ▸ hc0
      have hcK₁ : bp₁.actCode b < bp₁.K := by rw [hac₁, hK₁]; omega
      have hcv' := hv₁.promote_mid_coreValid (hM₁.symm ▸ hb) hc0₁ hcK₁
        (by rw [hac₁, hr₁]; exact hcur_r) htr_cur
      obtain ⟨hcur₁, hac_b, hac_ne⟩ := promoteMid_actCur hc0₁ hcK₁
      obtain ⟨hP₁_lt, hP₁_tag, _⟩ := hv₁.act_fwd b (hM₁.symm ▸ hb) hc0₁
      obtain ⟨_, htb_P₁⟩ := hv₁.tb_fwd (bp₁.actBlk b) hP₁_lt.le (Or.inr hP₁_tag)
      have htp' : ∀ b' loc', (promoteMidState bp₁ b).toPhys b' loc' = bp₁.toPhys b' loc' := by
        intro b' loc'; set bp' := promoteMidState bp₁ b; unfold toPhys; dsimp only
        rw [show bp'.q = bp₁.q from rfl, show bp'.K = bp₁.K from rfl,
          show bp'.slabOf = bp₁.slabOf from rfl, show bp'.actBlk = bp₁.actBlk from rfl,
          show bp'.head = bp₁.head from rfl, show bp'.tailRing = bp₁.tailRing from rfl,
          show bp'.effBlk = bp₁.effBlk from rfl, show bp'.physOfTail = bp₁.physOfTail from rfl]
        by_cases hbe : b' = b
        · obtain rfl := hbe
          by_cases hsl : loc' < bp₁.q b' * bp₁.K
          · rw [ite_eq_left hsl, ite_eq_left hsl]
          · rw [ite_eq_right hsl, ite_eq_right hsl, hac_b, hcur₁]
            set k := loc' - bp₁.q b' * bp₁.K
            by_cases hlt : k < bp₁.actCode b' - 1
            · rw [ite_eq_left (by omega : k < bp₁.actCode b' - 1 + 1), ite_eq_left hlt]
            · by_cases heq : k = bp₁.actCode b' - 1
              · rw [heq, ite_eq_left (by omega : bp₁.actCode b' - 1 < bp₁.actCode b' - 1 + 1),
                  ite_eq_right (by omega), htr_cur]; unfold physOfTail
                rw [Nat.mul_add_div_of_lt _ (by omega : bp₁.actCode b' - 1 < bp₁.K),
                  Nat.mul_add_mod_of_lt (by omega : bp₁.actCode b' - 1 < bp₁.K), htb_P₁]
              · rw [ite_eq_right (by omega : ¬(k < bp₁.actCode b' - 1 + 1)), ite_eq_right hlt]
        · rw [hac_ne b' hbe]
      exact ⟨hcv', hn₁, hbc₁, hsw_lt, fun arr b' loc' hb' hloc' =>
        (congrArg _ (htp' b' loc')).trans (harr₁ arr b' loc' hb' hloc')⟩
    · rw [ite_eq_right hmid]; dsimp only
      have hc_eq : bp.actCode b = bp.K := by omega
      have htr_K : bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) =
          bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.K - 1) := by
        rwa [show bp₁.actCode b = bp₁.K by rw [hac₁, hc_eq, hK₁]] at htr_cur
      have hcv' := hv₁.promote_commit_coreValid (hM₁.symm ▸ hb) (by rw [hac₁, hK₁, hc_eq])
        (by rw [hK₁, hr₁]; omega) (by rw [hq₁, hms₁]; exact hprom_q hc_eq) htr_K
      obtain ⟨hbc', htp'⟩ := hv₁.promote_commit_toPhys (hM₁.symm ▸ hb)
        (by rw [hac₁, hK₁, hc_eq]) (by rw [hK₁, hr₁]; omega) htr_K
      exact ⟨hcv', hn₁, fun b' => (hbc' b').trans (hbc₁ b'), hsw_lt, fun arr b' loc' hb' hloc' =>
        (congrArg _ (htp' b' (hM₁.symm ▸ hb') loc' (hbc₁ b' ▸ hloc'))).trans
          (harr₁ arr b' loc' hb' hloc')⟩

/-- `actStepOne` preserves `CoreValid`, `nSide`, `bktCount`, swap index bounds `< nSide`, and
every live `(b', loc')` lookup across `applySwaps osw.toList`. -/
theorem CoreValid.actStepOne_spec {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hprom_q : bp.actCode b = bp.K → bp.q b < bp.maxSlabs) :
    let (bp', osw) := bp.actStepOne b
    bp'.CoreValid ∧
    bp'.nSide = bp.nSide ∧
    (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  by_cases hc0 : bp.actCode b = 0
  · unfold actStepOne; rw [ite_eq_left hc0]
    exact ⟨hv, rfl, fun _ => rfl, fun _ h => by simp at h, fun _ _ _ _ _ => rfl⟩
  · by_cases hcK : bp.actCode b ≤ bp.K
    · exact hv.promote_step_spec hb hc0 hcK hprom_q
    · have hds := hv.demote_step_spec hb (lt_of_not_ge hcK)
      rcases hst : bp.actStepOne b with ⟨bp', osw⟩
      rw [hst] at hds
      obtain ⟨hcv', hn', hbc', hosw, htp'⟩ := hds
      subst hosw
      exact ⟨hcv', hn', hbc', fun _ h => by simp at h, fun arr b' loc' hb' hloc' =>
        congrArg arr (htp' b' hb' loc' hloc')⟩

private theorem CoreValid.maybeStart_promote_spec {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (h5 : 5 ≤ bp.unresLen) :
    let bp' := maybeStartPromoteState bp b
    bp'.CoreValid ∧ bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp'.toPhys b' loc' = bp.toPhys b' loc') := by
  have hK := hv.K_pos
  obtain ⟨_, hidx_lt, _, hP_avoids⟩ := hv.findPromoteIdx_spec h5
  obtain ⟨hP_lt, hP_tag0, _⟩ := hv.unres_fwd bp.findPromoteIdx hidx_lt
  set P_act := bp.unresStack bp.findPromoteIdx; set bp' := maybeStartPromoteState bp b
  have hac_eq : ∀ b', bp'.actCur b' = bp.actCur b' := fun b' => by
    by_cases he : b' = b
    · obtain rfl := he
      rw [actCur_of_val (Function.update_self ..), actCur_of_val hc0, ite_eq_left rfl,
        ite_eq_right (by decide), ite_eq_left (by change 1 ≤ bp.K; omega)]
    · exact actCur_of_eq rfl (Function.update_of_ne he ..)
  have htag_P : bp'.blkTag P_act = 2 := Function.update_self ..
  have htag_ne : ∀ P ≠ P_act, bp'.blkTag P = bp.blkTag P := fun _ h => Function.update_of_ne h ..
  have hm1_ne0 : ∀ P, bp.blkTag P ≠ 0 → bp'.blkMeta1 P = bp.blkMeta1 P := fun P ht =>
    (Function.update_of_ne (fun h => ht (by rw [h]; exact hP_tag0)) ..).trans
      (hv.unresRemoveAt_blkMeta1_ne0 ht)
  have hdom_u : ∀ P, (P < bp'.bFull ∧ bp'.blkTag P = 0) ↔
      (P < bp.bFull ∧ bp.blkTag P = 0 ∧ P ≠ P_act) := fun P => by
    by_cases hPe : P = P_act
    · subst hPe; simp [htag_P]
    · simp [htag_ne P hPe, hPe, show bp'.bFull = bp.bFull from rfl]
  obtain ⟨hu_f, hu_b⟩ := hv.unresRemoveAt_unres (bp' := bp') hidx_lt rfl rfl
    (fun P hP ht0 => Function.update_of_ne ((hdom_u P).mp ⟨hP, ht0⟩).2.2 ..) hdom_u
  obtain ⟨hs_f, hs_b⟩ := hv.retag_preserves_slab bp' (P₀ := P_act) (by rw [hP_tag0]; decide)
    (by rw [htag_P]; decide) rfl rfl rfl rfl rfl htag_ne (fun P _ ht1 => hm1_ne0 P (by omega))
  obtain ⟨ha_f, ha_b⟩ := hv.retag_act_add bp' hb hc0 hP_lt (by rw [hP_tag0]; decide) rfl rfl
    (Function.update_self ..) (fun b' hne => Function.update_of_ne hne ..)
    (by change Function.update bp.actCode b 1 b ≠ 0; rw [Function.update_self]; decide)
    (fun b' hne => Function.update_of_ne hne ..) htag_P htag_ne (Function.update_self ..)
    (fun P _ ht2 => hm1_ne0 P (by omega))
  obtain ⟨htb_f, hft_v, hft_i, hthw_s, hthw_m⟩ := hv.tb_inv_of_same_tag02 (bp' := bp')
    rfl rfl rfl rfl rfl rfl rfl fun P _ => by
      by_cases hPe : P = P_act
      · subst hPe; simp [htag_P, hP_tag0]
      · simp [htag_ne P hPe]
  obtain ⟨hbt_lt, hbt_top⟩ :=
    hv.blkTag_lt_top_of_retag bp' hP_lt rfl (by rw [htag_P]; decide) htag_ne
  obtain ⟨a1, a2, a3, _, a5⟩ := hv.bkt_bounds b hb
  refine ⟨
    { M_pos := hv.M_pos, K_ge := hv.K_ge, blkTag_lt := hbt_lt, blkTag_top := hbt_top
      bkt_bounds := hv.bkt_bounds_of_single_bkt bp' rfl rfl rfl
        ⟨a1, a2, a3, by change Function.update bp.actCode b 1 b ≤ 2 * bp.K
                        rw [Function.update_self]; omega,
          by rw [hac_eq]; exact a5⟩
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun b' hne => Function.update_of_ne hne ..)
      unres_fwd := hu_f, unres_bwd := hu_b, slab_fwd := hs_f, slab_bwd := hs_b
      act_fwd := ha_f, act_bwd := ha_b, tb_fwd := htb_f, freeTb_valid := hft_v
      freeTb_inj := hft_i, tbHighWater_supply := hthw_s, tbHighWater_le_max := hthw_m
      topSwap_act_le := hv.topSwap_act_le
      topSwap_valid := fun ha => by
        change bp.topSwapAct = 1 at ha
        obtain ⟨b1, b2, b3, b4, b5⟩ := hv.topSwap_valid ha
        have hne : bp.topSwapDst ≠ P_act :=
          hP_avoids.elim (fun h0 => by omega) (fun h => h.1.symm)
        exact ⟨b1, b2, b3, by change bp'.blkTag bp.topSwapDst = 0; rw [htag_ne _ hne]; exact b4, b5⟩
      tail_fwd := fun b' hb' k hge hlt => ?_, tail_bwd := fun P hP off hoff hdom hor => ?_ },
    rfl, fun _ => rfl, fun b' _ loc' _ => ?_⟩
  · rw [hac_eq] at hge
    have htf := hv.tail_fwd b' hb' k hge hlt; dsimp only at htf
    refine ⟨htf.1, htf.2.1, htf.2.2.1, ?_, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
    set P := bp.tbPhysBlk (bp.tailRing b' ((bp.head b' + k) % (6 * bp.K)) / bp.K)
    change (bp'.blkTag P = 0 ∧ _) ∨ (P < _ ∧ bp'.blkTag P = 2 ∧ bp'.actCur (bp'.blkMeta1 P) ≤ _)
    by_cases hPe : P = P_act
    · rw [hPe]; refine Or.inr ⟨hP_lt, htag_P, ?_⟩
      rw [show bp'.blkMeta1 P_act = b from Function.update_self .., hac_eq,
        actCur_of_val hc0, ite_eq_left rfl]; exact Nat.zero_le _
    · rw [htag_ne P hPe]
      rcases htf.2.2.2.1 with h0 | ⟨hPl, ht2, hgo⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hPl, ht2, by rw [hm1_ne0 P (by omega), hac_eq]; exact hgo⟩
  · have hor₁ : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off) := by
      by_cases hPe : P = P_act
      · exact Or.inl (hPe ▸ hP_tag0)
      · exact hor.imp (fun h0 => by rwa [htag_ne P hPe] at h0) fun ⟨h2, hgo⟩ => by
          rw [htag_ne P hPe] at h2
          rw [hm1_ne0 P (by omega), hac_eq] at hgo; exact ⟨h2, hgo⟩
    have htb := hv.tail_bwd P hP off hoff hdom hor₁
    change _ ∧ _ ∧ bp'.actCur _ ≤ _ ∧ _; rwa [hac_eq]
  · unfold toPhys; dsimp only
    rw [show bp'.q = bp.q from rfl, show bp'.K = bp.K from rfl,
      show bp'.slabOf = bp.slabOf from rfl, show bp'.head = bp.head from rfl,
      show bp'.tailRing = bp.tailRing from rfl, show bp'.effBlk = bp.effBlk from rfl,
      show bp'.physOfTail = bp.physOfTail from rfl, hac_eq]
    by_cases h1 : loc' < bp.q b' * bp.K
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : loc' - bp.q b' * bp.K < bp.actCur b'
      · have hne : b' ≠ b := fun h => actCode_ne_zero_of_lt_actCur h2 (h ▸ hc0)
        rw [ite_eq_left h2, ite_eq_left h2,
          show bp'.actBlk b' = bp.actBlk b' from Function.update_of_ne hne ..]
      · rw [ite_eq_right h2, ite_eq_right h2]

private theorem CoreValid.maybeStart_demote_meta {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hq_pos : 0 < bp.q b) :
    let P_act := bp.slabOf b (bp.q b - 1)
    let bp' := maybeStartDemoteState bp b
    P_act < bp.bFull ∧ bp.blkTag P_act = 1 ∧ bp.blkMeta1 P_act = b ∧
    bp.blkMeta2 P_act = bp.q b - 1 ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧
    bp'.bFull = bp.bFull ∧ bp'.rem = bp.rem ∧ bp'.actCur b = bp.K ∧
    (∀ b' ≠ b, bp'.actCur b' = bp.actCur b') ∧
    bp'.blkTag P_act = 2 ∧ (∀ P ≠ P_act, bp'.blkTag P = bp.blkTag P) ∧
    (∀ P ≠ P_act, bp'.blkMeta1 P = bp.blkMeta1 P) ∧
    (∀ P ≠ P_act, bp'.blkMeta2 P = bp.blkMeta2 P) ∧
    (∀ P o, bp'.effBlk P o = bp.effBlk P o) := by
  have hK := hv.K_pos
  set P_act := bp.slabOf b (bp.q b - 1)
  obtain ⟨hP_lt, hP_tag1, hP_m1, hP_m2⟩ := hv.slab_fwd b hb (bp.q b - 1) (by omega)
  obtain ⟨hM₁, hK₁, _, hn₁, _, _, _, hac₁, _, _, _, hbt₁, hm1₁, _, _, _, _,
    htsa₁, htss₁, htsd₁, htsc₁, hm2₁⟩ := bp.allocTbFor_unchanged P_act
  set bp' := maybeStartDemoteState bp b
  refine ⟨hP_lt, hP_tag1, hP_m1, hP_m2, hM₁, hK₁,
    by dsimp only [bFull, bp', maybeStartDemoteState]; rw [hn₁, hK₁],
    by dsimp only [rem, bp', maybeStartDemoteState]; rw [hn₁, hK₁], ?_,
    fun b' hne => actCur_of_eq hK₁ ((Function.update_of_ne hne ..).trans (congrFun hac₁ b')),
    Function.update_self .., fun P hne => (Function.update_of_ne hne ..).trans (congrFun hbt₁ P),
    fun P hne => (Function.update_of_ne hne ..).trans (congrFun hm1₁ P), hm2₁, fun P o => by
      unfold effBlk; rw [show bp'.topSwapAct = bp.topSwapAct from htsa₁,
        show bp'.topSwapCur = bp.topSwapCur from htsc₁,
        show bp'.topSwapSrc = bp.topSwapSrc from htss₁,
        show bp'.topSwapDst = bp.topSwapDst from htsd₁]⟩
  rw [actCur_of_val (Function.update_self ..), show bp'.K = bp.K from hK₁,
    ite_eq_right (by omega), ite_eq_right (by omega)]; omega

private theorem CoreValid.maybeStart_demote_tb_inv {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hq_pos : 0 < bp.q b) :
    let bp' := maybeStartDemoteState bp b
    bp'.TbAllocInv ∧
    (∀ bi ki, bi < bp.M → bp.actCur bi ≤ ki → ki < bp.r bi →
      let ti := bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K))
      bp.tbPhysBlk (ti / bp.K) ≠ bp.slabOf b (bp.q b - 1) ∧
      bp'.tbPhysBlk (ti / bp.K) = bp.tbPhysBlk (ti / bp.K)) := by
  set P_act := bp.slabOf b (bp.q b - 1)
  obtain ⟨hP_lt, hP_tag1, _, _, hM', _, hBf', _, _, _, htag_P, htag_ne, _, hm2_ne, _⟩ :=
    hv.maybeStart_demote_meta hb hq_pos
  set bp' := maybeStartDemoteState bp b
  have hdom_tb : ∀ P, (P ≤ bp'.bFull ∧ (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2)) ↔
      ((P ≤ bp.bFull ∧ (bp.blkTag P = 0 ∨ bp.blkTag P = 2)) ∨ P = P_act) := fun P => by
    rw [hBf']
    by_cases hPe : P = P_act
    · subst hPe; exact ⟨fun _ => Or.inr rfl, fun _ => ⟨hP_lt.le, Or.inr htag_P⟩⟩
    · simp [htag_ne P hPe, hPe]
  have htb_inv : bp'.TbAllocInv :=
    hv.allocTbFor_inv (bp' := bp') (P_in := P_act) (fun h => by rw [hP_tag1] at h; omega)
      hM' rfl rfl rfl rfl (fun _ _ _ => rfl) hdom_tb
  refine ⟨htb_inv, fun bi ki hbi hge hlt => ?_⟩
  have htf := hv.tail_fwd bi hbi ki hge hlt; dsimp only at htf
  set ti := bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K))
  have hP02 := htf.2.2.2.1.imp And.left (fun h => h.2.1)
  have hne : bp.tbPhysBlk (ti / bp.K) ≠ P_act := fun h => by rw [h, hP_tag1] at hP02; omega
  have h1 := (htb_inv.1 _ (hBf'.symm ▸ htf.2.1) ((hdom_tb _).mpr (Or.inl ⟨htf.2.1, hP02⟩)).2).2
  exact ⟨hne, by rwa [hm2_ne _ hne, htf.2.2.1] at h1⟩

private theorem CoreValid.maybeStart_demote_tailInv {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b)
    (hr_le : 2 * bp.r b ≤ 7 * bp.K) :
    TailInv (maybeStartDemoteState bp b) := by
  set P_act := bp.slabOf b (bp.q b - 1)
  obtain ⟨_, _, _, _, hM', hK', hBf', hrem', hac_b, hac_ne, htag_P, htag_ne, hm1_ne, hm2_ne, _⟩ :=
    hv.maybeStart_demote_meta hb hq_pos
  obtain ⟨_, _, _, _, _, hr₁, hhd₁, _, _, _, htr₁, _, _, _, _, hob₁, htor₁, _, _, _, _, _⟩ :=
    bp.allocTbFor_unchanged P_act
  set bp' := maybeStartDemoteState bp b
  have hcur0 : bp.actCur b = 0 := by rw [actCur_of_val hc0, ite_eq_left rfl]
  have htb_live := (hv.maybeStart_demote_tb_inv hb hq_pos).2
  refine ⟨fun b' hb' k hge hlt => ?_, fun P hP off hoff hdom hor => ?_⟩
  · rw [hM'] at hb'
    have hcall : ∃ k₀, bp.actCur b' ≤ k₀ ∧ k₀ < bp.r b' ∧
        (bp'.head b' + k) % (6 * bp.K) = (bp.head b' + k₀) % (6 * bp.K) := by
      by_cases he : b' = b
      · obtain rfl := he
        rw [show bp'.r b' = bp.r b' + bp.K from Function.update_self ..] at hlt
        rw [hac_b] at hge
        rw [show bp'.head b' = (bp.head b' + 5 * bp.K) % (6 * bp.K) from Function.update_self ..,
          Nat.mod_add_mod, Nat.add_assoc]
        refine ⟨k - bp.K, by rw [hcur0]; exact Nat.zero_le _, by omega, ?_⟩
        rw [show bp.head b' + (5 * bp.K + k) = 6 * bp.K + (bp.head b' + (k - bp.K)) by omega,
          Nat.add_mod_left]
      · rw [show bp'.r b' = bp.r b' from
            (Function.update_of_ne he ..).trans (congrFun hr₁ b')] at hlt
        rw [hac_ne b' he] at hge
        exact ⟨k, hge, hlt, by
          rw [show bp'.head b' = bp.head b' from
            (Function.update_of_ne he ..).trans (congrFun hhd₁ b')]⟩
    obtain ⟨k₀, hge₀, hlt₀, hrk_eq⟩ := hcall
    have htf := hv.tail_fwd b' hb' k₀ hge₀ hlt₀; dsimp only at htf
    obtain ⟨hneP, htb_e⟩ := htb_live b' k₀ hb' hge₀ hlt₀
    dsimp only
    rw [hM', hK', hBf', hrem', show bp'.tailRing = bp.tailRing from htr₁,
      show bp'.tailOwnerBkt = bp.tailOwnerBkt from hob₁,
      show bp'.tailOwnerRing = bp.tailOwnerRing from htor₁,
      hrk_eq, htb_e, hm2_ne _ hneP, htag_ne _ hneP, hm1_ne _ hneP]
    refine ⟨htf.1, htf.2.1, htf.2.2.1, ?_, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
    rcases htf.2.2.2.1 with h0 | ⟨hPl, ht2, hgo⟩
    · exact Or.inl h0
    · have hbm : bp.blkMeta1 _ ≠ b := fun h => (hv.act_bwd _ hPl ht2).2.1 (h ▸ hc0)
      exact Or.inr ⟨hPl, ht2, by rwa [hac_ne _ hbm]⟩
  · rw [hBf'] at hP; rw [hK'] at hoff; rw [hBf', hrem'] at hdom
    have hneP : P ≠ P_act := fun h => by
      subst h; have hmP : bp'.blkMeta1 P_act = b := Function.update_self ..
      rw [htag_P, hmP, hac_b] at hor; omega
    rw [htag_ne P hneP, hm1_ne P hneP] at hor
    have hor₁ : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off) :=
      hor.imp id fun ⟨h2, hgo⟩ => ⟨h2, by
        have hPl : P < bp.bFull := by
          by_contra hg
          rw [show P = bp.bFull by omega, hv.blkTag_top] at h2; exact absurd h2 (by decide)
        have hbm : bp.blkMeta1 P ≠ b := fun h => (hv.act_bwd P hPl h2).2.1 (h ▸ hc0)
        rwa [hac_ne _ hbm] at hgo⟩
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv.tail_bwd P hP off hoff hdom hor₁
    dsimp only
    rw [hM', hK', show bp'.tailRing = bp.tailRing from htr₁,
      show bp'.tailOwnerBkt = bp.tailOwnerBkt from hob₁,
      show bp'.tailOwnerRing = bp.tailOwnerRing from htor₁, hm2_ne P hneP]
    set t := bp.blkMeta2 P * bp.K + off
    by_cases hbe : bp.tailOwnerBkt t = b
    · have hco := circOffset_add_shift (hd := bp.head b) (shift := 5 * bp.K) hrko
        (by rw [hbe] at hlt'; omega :
          bp.K + circOffset (6 * bp.K) (bp.head b) (bp.tailOwnerRing t) < 6 * bp.K)
        (by rw [show bp.head b + 5 * bp.K +
          (bp.K + circOffset (6 * bp.K) (bp.head b) (bp.tailOwnerRing t)) =
            6 * bp.K + (bp.head b + circOffset (6 * bp.K) (bp.head b) (bp.tailOwnerRing t)) by
            omega, Nat.add_mod_left]) rfl
      rw [hbe, show bp'.head b = (bp.head b + 5 * bp.K) % (6 * bp.K) from Function.update_self ..,
        show bp'.r b = bp.r b + bp.K from Function.update_self .., hac_b, hco]
      rw [hbe] at hlt'; exact ⟨hb, hrko, by omega, by omega, hbe ▸ htr⟩
    · rw [show bp'.head _ = bp.head _ from
          (Function.update_of_ne hbe ..).trans (congrFun hhd₁ _),
        show bp'.r _ = bp.r _ from
          (Function.update_of_ne hbe ..).trans (congrFun hr₁ _), hac_ne _ hbe]
      exact ⟨hbo, hrko, hge, hlt', htr⟩

private theorem CoreValid.maybeStart_demote_coreValid {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b)
    (hr_le : 2 * bp.r b ≤ 7 * bp.K) :
    (maybeStartDemoteState bp b).CoreValid := by
  have hK := hv.K_pos
  set vp := bp.q b - 1; set P_act := bp.slabOf b vp; set bp' := maybeStartDemoteState bp b
  obtain ⟨hP_lt, hP_tag1, hP_m1, hP_m2, hM', hK', hBf', _, hac_b, _, htag_P, htag_ne, hm1_ne,
    hm2_ne, _⟩ := hv.maybeStart_demote_meta hb hq_pos
  obtain ⟨_, _, hms₁, _, hq₁, hr₁, hhd₁, hac₁, hab₁, hsl₁, _, _, _, huL₁, huS₁,
    _, _, htsa₁, htss₁, htsd₁, htsc₁, _⟩ := bp.allocTbFor_unchanged P_act
  obtain ⟨⟨htb_f, hft_v, hft_i, hthw_s, hthw_m⟩, _⟩ := hv.maybeStart_demote_tb_inv hb hq_pos
  obtain ⟨hu_f, hu_b⟩ := hv.retag_preserves_unres bp' (P₀ := P_act) (by rw [hP_tag1]; decide)
    (by rw [htag_P]; decide) hBf' huL₁ huS₁ htag_ne hm1_ne
  obtain ⟨ha_f, ha_b⟩ := hv.retag_act_add bp' hb hc0 hP_lt (by rw [hP_tag1]; decide) hM' hBf'
    (Function.update_self ..)
    (fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hab₁ b'))
    (by change Function.update (bp.allocTbFor P_act).actCode b (2 * bp.K) b ≠ 0
        rw [Function.update_self]; omega)
    (fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hac₁ b'))
    htag_P htag_ne (Function.update_self ..)
    (fun P _ ht2 => hm1_ne P (fun h => by rw [h, hP_tag1] at ht2; omega))
  obtain ⟨hbt_lt, hbt_top⟩ :=
    hv.blkTag_lt_top_of_retag bp' hP_lt hBf' (by rw [htag_P]; decide) htag_ne
  obtain ⟨htf, htb⟩ := hv.maybeStart_demote_tailInv hb hc0 hq_pos hr_le
  obtain ⟨a1, _, _, _, _⟩ := hv.bkt_bounds b hb
  refine
    { M_pos := hM'.symm ▸ hv.M_pos, K_ge := hK'.symm ▸ hv.K_ge
      blkTag_lt := hbt_lt, blkTag_top := hbt_top
      bkt_bounds := hv.bkt_bounds_of_single_bkt bp' hM' hK' hms₁
        ⟨by rw [show bp'.q b = vp from Function.update_self ..,
                show bp'.maxSlabs = bp.maxSlabs from hms₁]; omega,
          by rw [show bp'.r b = bp.r b + bp.K from Function.update_self .., hK']; omega,
          by rw [show bp'.head b = _ from Function.update_self .., hK']
             exact Nat.mod_lt _ (by omega),
          by rw [show bp'.actCode b = 2 * bp.K from Function.update_self .., hK'],
          by rw [hac_b, show bp'.r b = bp.r b + bp.K from Function.update_self ..]; omega⟩
        (fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hq₁ b'))
        (fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hr₁ b'))
        (fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hhd₁ b'))
        (fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hac₁ b'))
      unres_fwd := hu_f, unres_bwd := hu_b, act_fwd := ha_f, act_bwd := ha_b
      tb_fwd := htb_f, freeTb_valid := hft_v, freeTb_inj := hft_i
      tbHighWater_supply := hthw_s, tbHighWater_le_max := hthw_m
      topSwap_act_le := htsa₁.symm ▸ hv.topSwap_act_le
      topSwap_valid := hv.retag_preserves_topSwap bp' (P₀ := P_act) (by rw [hP_tag1]; decide)
        hK' hBf' htsa₁ htss₁ htsd₁ htsc₁ htag_ne
      slab_fwd := fun b' hb' v hv_lt => ?_, slab_bwd := fun P hP ht1 => ?_
      tail_fwd := htf, tail_bwd := htb }
  · rw [hM'] at hb'
    have hv_lt' : v < bp.q b' ∧ ¬(b' = b ∧ v = vp) := by
      by_cases he : b' = b
      · obtain rfl := he; rw [show bp'.q b' = vp from Function.update_self ..] at hv_lt
        exact ⟨by omega, by omega⟩
      · rw [show bp'.q b' = bp.q b' from
            (Function.update_of_ne he ..).trans (congrFun hq₁ b')] at hv_lt
        exact ⟨hv_lt, fun h => he h.1⟩
    obtain ⟨s1, s2, s3, s4⟩ := hv.slab_fwd b' hb' v hv_lt'.1
    have hne : bp.slabOf b' v ≠ P_act :=
      fun h => hv_lt'.2 ⟨s3.symm.trans (h ▸ hP_m1), s4.symm.trans (h ▸ hP_m2)⟩
    rw [show bp'.slabOf = bp.slabOf from hsl₁, hBf', htag_ne _ hne, hm1_ne _ hne, hm2_ne _ hne]
    exact ⟨s1, s2, s3, s4⟩
  · rw [hBf'] at hP
    have hne : P ≠ P_act := fun h => by subst h; rw [htag_P] at ht1; exact absurd ht1 (by decide)
    rw [htag_ne P hne] at ht1
    obtain ⟨s1, s2, s3⟩ := hv.slab_bwd P hP ht1
    rw [hM', show bp'.slabOf = bp.slabOf from hsl₁, hm1_ne P hne, hm2_ne P hne]
    refine ⟨s1, ?_, s3⟩
    by_cases he : bp.blkMeta1 P = b
    · rw [he, show bp'.q b = vp from Function.update_self ..]; rw [he] at s2
      have hvne : bp.blkMeta2 P ≠ vp := fun h => hne (s3.symm.trans (by rw [he, h]))
      omega
    · rw [show bp'.q _ = bp.q _ from (Function.update_of_ne he ..).trans (congrFun hq₁ _)]; exact s2

private theorem CoreValid.maybeStart_demote_toPhys {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b) :
    let bp' := maybeStartDemoteState bp b
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp'.toPhys b' loc' = bp.toPhys b' loc') := by
  set vp := bp.q b - 1
  set P_act := bp.slabOf b vp
  obtain ⟨_, _, _, _, _, hK', _, _, hac_b, hac_ne, _, _, _, _, heff'⟩ :=
    hv.maybeStart_demote_meta hb hq_pos
  obtain ⟨_, _, _, hn₁, hq₁, hr₁, hhd₁, _, hab₁, hsl₁, htr₁, _, _, _, _,
    _, _, _, _, _, _, _⟩ := bp.allocTbFor_unchanged P_act
  set bp' := maybeStartDemoteState bp b
  have hcur0 : bp.actCur b = 0 := by rw [actCur_of_val hc0, ite_eq_left rfl]
  have htb_live := (hv.maybeStart_demote_tb_inv hb hq_pos).2
  have hpot_old : ∀ bi ki, bi < bp.M → bp.actCur bi ≤ ki → ki < bp.r bi →
      bp'.physOfTail (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K))) =
        bp.physOfTail (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K))) :=
    fun bi ki hbi hge hlt => by
    unfold physOfTail; rw [hK', heff', (htb_live bi ki hbi hge hlt).2]
  have hq_eq : vp * bp.K + bp.K = bp.q b * bp.K := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hq_pos]
  refine ⟨hn₁, fun b' => ?_, fun b' hb' loc' hloc' => ?_⟩
  · unfold bktCount; rw [hK']
    by_cases he : b' = b
    · obtain rfl := he
      rw [show bp'.q b' = vp from Function.update_self ..,
        show bp'.r b' = bp.r b' + bp.K from Function.update_self ..]; omega
    · rw [show bp'.q b' = bp.q b' from (Function.update_of_ne he ..).trans (congrFun hq₁ b'),
        show bp'.r b' = bp.r b' from (Function.update_of_ne he ..).trans (congrFun hr₁ b')]
  · unfold toPhys; dsimp only
    rw [hK', show bp'.slabOf = bp.slabOf from hsl₁, show bp'.tailRing = bp.tailRing from htr₁]
    by_cases he : b' = b
    · obtain rfl := he
      rw [show bp'.q b' = vp from Function.update_self ..,
        show bp'.head b' = (bp.head b' + 5 * bp.K) % (6 * bp.K) from Function.update_self ..,
        show bp'.actBlk b' = P_act from Function.update_self .., hac_b, hcur0]
      by_cases h1 : loc' < vp * bp.K
      · rw [ite_eq_left h1, ite_eq_left (by omega : loc' < bp.q b' * bp.K), heff']
      · by_cases h2 : loc' < bp.q b' * bp.K
        · obtain ⟨hdv, hmd⟩ :=
            div_mod_of_between (Nat.le_of_not_lt h1) (by rw [Nat.add_one_mul]; omega)
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega : loc' - vp * bp.K < bp.K),
            hdv, hmd, heff']
        · rw [ite_eq_right h1, ite_eq_right h2,
            ite_eq_right (by omega : ¬(loc' - vp * bp.K < bp.K)), ite_eq_right (Nat.not_lt_zero _),
            Nat.mod_add_mod, Nat.add_assoc,
            show bp.head b' + (5 * bp.K + (loc' - vp * bp.K)) =
              6 * bp.K + (bp.head b' + (loc' - bp.q b' * bp.K)) by omega, Nat.add_mod_left]
          exact hpot_old b' _ hb' (by rw [hcur0]; exact Nat.zero_le _)
            (by unfold bktCount at hloc'; omega)
    · rw [show bp'.q b' = bp.q b' from (Function.update_of_ne he ..).trans (congrFun hq₁ b'),
        show bp'.actBlk b' = bp.actBlk b' from
          (Function.update_of_ne he ..).trans (congrFun hab₁ b'),
        show bp'.head b' = bp.head b' from (Function.update_of_ne he ..).trans (congrFun hhd₁ b'),
        hac_ne b' he]
      split_ifs with h1 h2
      · exact congrArg (· * bp.K + loc' % bp.K) (heff' _ _)
      · exact congrArg (· * bp.K + _) (heff' _ _)
      · exact hpot_old b' _ hb' (Nat.le_of_not_lt h2) (by unfold bktCount at hloc'; omega)

/-- `maybeStartBktJob` preserves `CoreValid`, `nSide`, `bktCount`, and every live `toPhys`
coordinate (`0` physical swaps). -/
theorem CoreValid.maybeStartBktJob_spec {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) :
    let bp' := bp.maybeStartBktJob b
    bp'.CoreValid ∧
    bp'.nSide = bp.nSide ∧
    (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp'.toPhys b' loc' = bp.toPhys b' loc') := by
  unfold maybeStartBktJob
  by_cases hc : bp.actCode b ≠ 0
  · rw [ite_eq_left hc]; exact ⟨hv, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
  · rw [ite_eq_right hc]; push Not at hc
    by_cases hp : 5 * bp.K ≤ bp.r b ∧ bp.q b < bp.maxSlabs ∧ 5 ≤ bp.unresLen
    · rw [ite_eq_left hp]; exact hv.maybeStart_promote_spec hb hc hp.2.2
    · rw [ite_eq_right hp]
      by_cases hd : 0 < bp.q b ∧ 2 * bp.r b ≤ 7 * bp.K
      · rw [ite_eq_left hd]
        exact ⟨hv.maybeStart_demote_coreValid hb hc hd.1 hd.2,
          hv.maybeStart_demote_toPhys hb hc hd.1⟩
      · rw [ite_eq_right hd]; exact ⟨hv, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

/-- `commitTopSwap` preserves non-swap state fields and permutes `blkTag`, `blkMeta1`, `blkMeta2`,
and `unresStack` by `Equiv.swap topSwapSrc topSwapDst`. -/
theorem CoreValid.commitTopSwap_fields_and_unres {bp : BlockPoolState} (hv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) :
    let τ := Equiv.swap bp.topSwapSrc bp.topSwapDst
    let bp' := bp.commitTopSwap
    (bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧ bp'.nSide = bp.nSide ∧
      bp'.q = bp.q ∧ bp'.r = bp.r ∧ bp'.head = bp.head ∧ bp'.actCode = bp.actCode ∧
      bp'.tailRing = bp.tailRing ∧ bp'.unresLen = bp.unresLen ∧
      bp'.tbHighWater = bp.tbHighWater ∧ bp'.freeTbTop = bp.freeTbTop ∧
      bp'.freeTbStack = bp.freeTbStack ∧ bp'.tailOwnerBkt = bp.tailOwnerBkt ∧
      bp'.tailOwnerRing = bp.tailOwnerRing ∧ bp'.topSwapAct = 0) ∧
    (∀ P, bp'.blkTag P = bp.blkTag (τ P)) ∧
    (∀ P, bp'.blkMeta1 P = bp.blkMeta1 (τ P)) ∧
    (∀ P, bp'.blkMeta2 P = bp.blkMeta2 (τ P)) ∧
    (∀ i < bp.unresLen, bp'.unresStack i = τ (bp.unresStack i)) := by
  obtain ⟨_, hS_lt, hD_lt, hD_tag0, hSD⟩ := hv.topSwap_valid ha1
  set S := bp.topSwapSrc
  set D := bp.topSwapDst
  obtain ⟨_, hposD_eq⟩ := hv.unres_bwd D hD_lt hD_tag0
  have hfields : bp.commitTopSwap.M = bp.M ∧ bp.commitTopSwap.K = bp.K ∧
      bp.commitTopSwap.maxSlabs = bp.maxSlabs ∧ bp.commitTopSwap.nSide = bp.nSide ∧
      bp.commitTopSwap.q = bp.q ∧ bp.commitTopSwap.r = bp.r ∧ bp.commitTopSwap.head = bp.head ∧
      bp.commitTopSwap.actCode = bp.actCode ∧ bp.commitTopSwap.tailRing = bp.tailRing ∧
      bp.commitTopSwap.unresLen = bp.unresLen ∧ bp.commitTopSwap.tbHighWater = bp.tbHighWater ∧
      bp.commitTopSwap.freeTbTop = bp.freeTbTop ∧ bp.commitTopSwap.freeTbStack = bp.freeTbStack ∧
      bp.commitTopSwap.tailOwnerBkt = bp.tailOwnerBkt ∧
      bp.commitTopSwap.tailOwnerRing = bp.tailOwnerRing ∧ bp.commitTopSwap.topSwapAct = 0 ∧
      bp.commitTopSwap.blkTag = Function.update (Function.update bp.blkTag D (bp.blkTag S)) S 0 ∧
      bp.commitTopSwap.blkMeta1 =
        Function.update (Function.update bp.blkMeta1 D (bp.blkMeta1 S)) S (bp.blkMeta1 D) ∧
      bp.commitTopSwap.blkMeta2 =
        Function.update (Function.update bp.blkMeta2 D (bp.blkMeta2 S)) S (bp.blkMeta2 D) := by
    unfold commitTopSwap; dsimp only; split_ifs <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hbt, hm1, hm2⟩ :=
    hfields
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩,
    fun P => by
      rw [hbt, ← hD_tag0]; exact congrFun (Equiv.comp_swap_eq_update S D bp.blkTag).symm P,
    fun P => hm1 ▸ congrFun (Equiv.comp_swap_eq_update S D bp.blkMeta1).symm P,
    fun P => hm2 ▸ congrFun (Equiv.comp_swap_eq_update S D bp.blkMeta2).symm P, fun i hi => ?_⟩
  obtain ⟨_, ht0, hm1i⟩ := hv.unres_fwd i hi
  have hupd : bp.unresStack i ≠ S →
      Function.update bp.unresStack (bp.blkMeta1 D) S i = Equiv.swap S D (bp.unresStack i) :=
    fun hneS => by
      by_cases hiD : i = bp.blkMeta1 D
      · obtain rfl := hiD; rw [Function.update_self, hposD_eq]
        exact (Equiv.swap_apply_right S D).symm
      · rw [Function.update_of_ne hiD]
        have hneD : bp.unresStack i ≠ D := fun h => hiD (hm1i.symm.trans (by rw [h]))
        exact (Equiv.swap_apply_of_ne_of_ne hneS hneD).symm
  unfold commitTopSwap; dsimp only
  by_cases hS0 : bp.blkTag S = 0
  · rw [ite_eq_left hS0]; dsimp only
    obtain ⟨_, hmS_eq⟩ := hv.unres_bwd S hS_lt hS0
    by_cases hS : i = bp.blkMeta1 S
    · obtain rfl := hS; rw [Function.update_self, hmS_eq]; exact (Equiv.swap_apply_left S D).symm
    · rw [Function.update_of_ne hS]
      exact hupd fun h => hS (hm1i.symm.trans (by rw [h]))
  · rw [ite_eq_right hS0]
    split_ifs <;> exact hupd fun h => hS0 (h ▸ ht0)

private theorem CoreValid.commitTopSwap_tbPhysBlk {bp : BlockPoolState} (hv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) :
    ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
      bp.commitTopSwap.tbPhysBlk (bp.blkMeta2 P) = Equiv.swap bp.topSwapSrc bp.topSwapDst P := by
  obtain ⟨_, hS_lt, hD_lt, hD_tag0, hSD⟩ := hv.topSwap_valid ha1
  set S := bp.topSwapSrc
  set D := bp.topSwapDst
  obtain ⟨_, htbD_eq⟩ := hv.tb_fwd D hD_lt.le (Or.inl hD_tag0)
  intro P hP ht
  have htb_P := (hv.tb_fwd P hP ht).2
  have h_updD : P ≠ S → Function.update bp.tbPhysBlk (bp.blkMeta2 D) S (bp.blkMeta2 P) =
      Equiv.swap S D P := fun hPS => by
    by_cases hPD : P = D
    · obtain rfl := hPD; rw [Function.update_self]; exact (Equiv.swap_apply_right S D).symm
    · have hneD : bp.blkMeta2 P ≠ bp.blkMeta2 D := fun h => hPD (htb_P.symm.trans (h ▸ htbD_eq))
      rw [Function.update_of_ne hneD, htb_P]; exact (Equiv.swap_apply_of_ne_of_ne hPS hPD).symm
  have h_tb_swap : (bp.blkTag S = 0 ∨ bp.blkTag S = 2) →
      Function.update (Function.update bp.tbPhysBlk (bp.blkMeta2 D) S) (bp.blkMeta2 S) D
        (bp.blkMeta2 P) = Equiv.swap S D P := fun hS02 => by
    have htbS := (hv.tb_fwd S hS_lt.le hS02).2
    by_cases hPS : P = S
    · obtain rfl := hPS; rw [Function.update_self]; exact (Equiv.swap_apply_left S D).symm
    · have hneS : bp.blkMeta2 P ≠ bp.blkMeta2 S := fun h => hPS (htb_P.symm.trans (h ▸ htbS))
      rw [Function.update_of_ne hneS]; exact h_updD hPS
  unfold commitTopSwap; dsimp only
  by_cases hS0 : bp.blkTag S = 0
  · rw [ite_eq_left hS0]; exact h_tb_swap (Or.inl hS0)
  · rw [ite_eq_right hS0]
    by_cases hS1 : bp.blkTag S = 1
    · rw [ite_eq_left hS1]; dsimp only
      exact h_updD (fun h => by rw [h, hS1] at ht; omega)
    · rw [ite_eq_right hS1]
      exact h_tb_swap (Or.inr (by have := hv.blkTag_lt S hS_lt; omega))

private theorem CoreValid.commitTopSwap_owner_maps {bp : BlockPoolState} (hv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) :
    let τ := Equiv.swap bp.topSwapSrc bp.topSwapDst
    let bp' := bp.commitTopSwap
    (∀ b < bp.M, ∀ vp < bp.q b, bp'.slabOf b vp = τ (bp.slabOf b vp)) ∧
    (∀ b < bp.M, bp.actCode b ≠ 0 → bp'.actBlk b = τ (bp.actBlk b)) := by
  obtain ⟨_, hS_lt, _, hD_tag0, _⟩ := hv.topSwap_valid ha1
  set S := bp.topSwapSrc
  set D := bp.topSwapDst
  have hslab_ne : ∀ (hS1 : bp.blkTag S ≠ 1) b, b < bp.M → ∀ vp < bp.q b,
      bp.slabOf b vp = Equiv.swap S D (bp.slabOf b vp) := fun hS1 b hb vp hvp => by
    have h1 := (hv.slab_fwd b hb vp hvp).2.1
    exact (Equiv.swap_apply_of_ne_of_ne (fun h => hS1 (by rwa [← h]))
      (fun h => by rw [h, hD_tag0] at h1; omega)).symm
  have hact_ne : ∀ (hS2 : bp.blkTag S ≠ 2) b, b < bp.M → bp.actCode b ≠ 0 →
      bp.actBlk b = Equiv.swap S D (bp.actBlk b) := fun hS2 b hb hne => by
    have h1 := (hv.act_fwd b hb hne).2.1
    exact (Equiv.swap_apply_of_ne_of_ne (fun h => hS2 (by rwa [← h]))
      (fun h => by rw [h, hD_tag0] at h1; omega)).symm
  unfold commitTopSwap; dsimp only
  by_cases ht0 : bp.blkTag S = 0
  · rw [ite_eq_left ht0]; exact ⟨hslab_ne (by omega), hact_ne (by omega)⟩
  · rw [ite_eq_right ht0]
    by_cases ht1 : bp.blkTag S = 1
    · rw [ite_eq_left ht1]; dsimp only
      obtain ⟨_, _, hslS⟩ := hv.slab_bwd S hS_lt ht1
      refine ⟨fun b hb vp hvp => ?_, hact_ne (by omega)⟩
      obtain ⟨_, hs1, hm1, hm2⟩ := hv.slab_fwd b hb vp hvp
      have hneD : bp.slabOf b vp ≠ D :=
        fun h => by rw [h, hD_tag0] at hs1; exact absurd hs1 (by decide)
      by_cases hS : b = bp.blkMeta1 S ∧ vp = bp.blkMeta2 S
      · obtain ⟨rfl, rfl⟩ := hS
        rw [Function.update_self, Function.update_self, hslS]
        exact (Equiv.swap_apply_left S D).symm
      · rw [Function.update_update_apply_of_ne hS]
        have hneS : bp.slabOf b vp ≠ S :=
          fun h => hS ⟨hm1.symm.trans (by rw [h]), hm2.symm.trans (by rw [h])⟩
        exact (Equiv.swap_apply_of_ne_of_ne hneS hneD).symm
    · rw [ite_eq_right ht1]; dsimp only
      have ht2 : bp.blkTag S = 2 := by have := hv.blkTag_lt S hS_lt; omega
      obtain ⟨_, _, hacS⟩ := hv.act_bwd S hS_lt ht2
      refine ⟨hslab_ne ht1, fun b hb hne => ?_⟩
      obtain ⟨_, ha2, hm1⟩ := hv.act_fwd b hb hne
      have hneD : bp.actBlk b ≠ D :=
        fun h => by rw [h, hD_tag0] at ha2; exact absurd ha2 (by decide)
      by_cases hS : b = bp.blkMeta1 S
      · obtain rfl := hS; rw [Function.update_self, hacS]; exact (Equiv.swap_apply_left S D).symm
      · rw [Function.update_of_ne hS]
        have hneS : bp.actBlk b ≠ S := fun h => hS (hm1.symm.trans (by rw [h]))
        exact (Equiv.swap_apply_of_ne_of_ne hneS hneD).symm

private theorem CoreValid.commitTopSwap_coreValid {bp : BlockPoolState} (hv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) :
    bp.commitTopSwap.CoreValid := by
  obtain ⟨_, hS_lt, hD_lt, _, _⟩ := hv.topSwap_valid ha1
  have hτ_inv : ∀ P, Equiv.swap bp.topSwapSrc bp.topSwapDst
      (Equiv.swap bp.topSwapSrc bp.topSwapDst P) = P := Equiv.swap_apply_self _ _
  have hτ_lt : ∀ P, Equiv.swap bp.topSwapSrc bp.topSwapDst P < bp.bFull ↔ P < bp.bFull :=
    fun _ => swap_lt_iff hS_lt hD_lt
  have hτ_le : ∀ P, Equiv.swap bp.topSwapSrc bp.topSwapDst P ≤ bp.bFull ↔ P ≤ bp.bFull :=
    fun _ => swap_le_iff hS_lt.le hD_lt.le
  have hτ_top : Equiv.swap bp.topSwapSrc bp.topSwapDst bp.bFull = bp.bFull :=
    Equiv.swap_apply_of_ne_of_ne (ne_of_lt hS_lt).symm (ne_of_lt hD_lt).symm
  obtain ⟨hf, hbt, hm1, hm2, huS⟩ := hv.commitTopSwap_fields_and_unres ha1
  have htb := hv.commitTopSwap_tbPhysBlk ha1
  obtain ⟨hsl, hab⟩ := hv.commitTopSwap_owner_maps ha1
  obtain ⟨hM, hK, hms, hn, hq, hr, hhd, hac, htr, huL, hthw, hft, hfs, hob, hor, htsa⟩ := hf
  have hBf : bp.commitTopSwap.bFull = bp.bFull := by unfold bFull; rw [hn, hK]
  have hrem : bp.commitTopSwap.rem = bp.rem := by unfold rem; rw [hn, hK]
  have hacur : ∀ b, bp.commitTopSwap.actCur b = bp.actCur b :=
    fun b => actCur_of_eq hK (congrFun hac b)
  exact
    { M_pos := hM.symm ▸ hv.M_pos, K_ge := hK.symm ▸ hv.K_ge
      bkt_bounds := fun b hb => by
        rw [hM] at hb; rw [hq, hms, hr, hK, hhd, hac, hacur]; exact hv.bkt_bounds b hb
      blkTag_lt := fun P hP => by
        rw [hBf] at hP; rw [hbt]; exact hv.blkTag_lt _ ((hτ_lt P).mpr hP)
      blkTag_top := by rw [hBf, hbt, hτ_top]; exact hv.blkTag_top
      unres_fwd := fun i hi => by
        rw [huL] at hi; rw [huS i hi, hBf, hbt, hm1, hτ_lt, hτ_inv]; exact hv.unres_fwd i hi
      unres_bwd := fun P hP ht => by
        rw [hBf] at hP; rw [hbt] at ht; rw [hm1, huL]
        obtain ⟨a1, a2⟩ := hv.unres_bwd _ ((hτ_lt P).mpr hP) ht
        exact ⟨a1, by rw [huS _ a1, a2, hτ_inv]⟩
      slab_fwd := fun b hb vp hvp => by
        rw [hM] at hb; rw [hq] at hvp; rw [hsl b hb vp hvp, hBf, hbt, hm1, hm2, hτ_lt, hτ_inv]
        exact hv.slab_fwd b hb vp hvp
      slab_bwd := fun P hP ht => by
        rw [hBf] at hP; rw [hbt] at ht; rw [hM, hm1, hm2, hq]
        obtain ⟨a1, a2, a3⟩ := hv.slab_bwd _ ((hτ_lt P).mpr hP) ht
        exact ⟨a1, a2, by rw [hsl _ a1 _ a2, a3, hτ_inv]⟩
      act_fwd := fun b hb hne => by
        rw [hM] at hb; rw [hac] at hne; rw [hab b hb hne, hBf, hbt, hm1, hτ_lt, hτ_inv]
        exact hv.act_fwd b hb hne
      act_bwd := fun P hP ht => by
        rw [hBf] at hP; rw [hbt] at ht; rw [hM, hm1, hac]
        obtain ⟨a1, a2, a3⟩ := hv.act_bwd _ ((hτ_lt P).mpr hP) ht
        exact ⟨a1, a2, by rw [hab _ a1 a2, a3, hτ_inv]⟩
      tb_fwd := fun P hP ht => by
        rw [hBf] at hP; rw [hbt] at ht; rw [hm2, hthw]
        exact ⟨(hv.tb_fwd _ ((hτ_le P).mpr hP) ht).1, by rw [htb _ ((hτ_le P).mpr hP) ht, hτ_inv]⟩
      freeTb_valid := fun i hi => by
        rw [hft] at hi; rw [hfs, hthw]
        exact ⟨(hv.freeTb_valid i hi).1, fun P hP ht => by
          rw [hBf] at hP; rw [hbt] at ht; rw [hm2]
          exact (hv.freeTb_valid i hi).2 _ ((hτ_le P).mpr hP) ht⟩
      freeTb_inj := by rw [hft, hfs]; exact hv.freeTb_inj
      tbHighWater_supply := by
        rw [hthw, hft, hBf]
        have hcard : ((Finset.range (bp.bFull + 1)).filter
              (fun P => bp.commitTopSwap.blkTag P = 0 ∨ bp.commitTopSwap.blkTag P = 2)).card =
            ((Finset.range (bp.bFull + 1)).filter
              (fun P => bp.blkTag P = 0 ∨ bp.blkTag P = 2)).card :=
          Finset.card_bij (fun P _ => Equiv.swap bp.topSwapSrc bp.topSwapDst P)
            (fun P hP => by
              obtain ⟨hlt, ht⟩ := mem_filter.mp hP; rw [hbt] at ht
              exact mem_filter.mpr ⟨mem_range.mpr
                (Nat.lt_succ_of_le ((hτ_le P).mpr (Nat.lt_succ_iff.mp (mem_range.mp hlt)))), ht⟩)
            (fun _ _ _ _ he => by
              simpa only [hτ_inv] using congrArg (Equiv.swap bp.topSwapSrc bp.topSwapDst) he)
            (fun Q hQ => by
              obtain ⟨hlt, ht⟩ := mem_filter.mp hQ
              exact ⟨Equiv.swap bp.topSwapSrc bp.topSwapDst Q, mem_filter.mpr ⟨mem_range.mpr
                (Nat.lt_succ_of_le ((hτ_le Q).mpr (Nat.lt_succ_iff.mp (mem_range.mp hlt)))),
                by rwa [hbt, hτ_inv]⟩, hτ_inv Q⟩)
        rw [hcard]; exact hv.tbHighWater_supply
      tbHighWater_le_max := by rw [hthw, hM]; exact hv.tbHighWater_le_max
      topSwap_act_le := by rw [htsa]; decide
      topSwap_valid := fun h => by rw [htsa] at h; exact absurd h (by decide)
      tail_fwd := fun b hb k hge hlt => by
        rw [hM] at hb; rw [hacur] at hge; rw [hr] at hlt
        have htf := hv.tail_fwd b hb k hge hlt; dsimp only at htf ⊢
        rw [hM, hK, hBf, hrem, hhd, htr, hob, hor]
        set P := bp.tbPhysBlk (bp.tailRing b ((bp.head b + k) % (6 * bp.K)) / bp.K)
        have hP02 := htf.2.2.2.1.imp And.left (fun h => h.2.1)
        have htb' : bp.commitTopSwap.tbPhysBlk
            (bp.tailRing b ((bp.head b + k) % (6 * bp.K)) / bp.K) =
            Equiv.swap bp.topSwapSrc bp.topSwapDst P := by
          rw [← htf.2.2.1]; exact htb P htf.2.1 hP02
        rw [htb', hτ_le, hbt, hm1, hm2, hτ_inv, hτ_lt, hacur]; exact htf
      tail_bwd := fun P hP off hoff hdom hor' => by
        rw [hBf] at hP; rw [hK] at hoff; rw [hBf, hrem] at hdom
        rw [hbt, hm1, hacur] at hor'; dsimp only
        rw [hM, hK, hr, hhd, htr, hob, hor, hm2, hacur]
        exact hv.tail_bwd _ ((hτ_le P).mpr hP) off hoff (by rwa [hτ_lt]) hor' }

private theorem CoreValid.commitTopSwap_toPhys {bp : BlockPoolState} (hv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) :
    let bp' := bp.commitTopSwap
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b',
      bp'.toPhys b' loc' = ({ bp with topSwapCur := bp.K } : BlockPoolState).toPhys b' loc') := by
  obtain ⟨hf, _, _, _, _⟩ := hv.commitTopSwap_fields_and_unres ha1
  have htb := hv.commitTopSwap_tbPhysBlk ha1
  obtain ⟨hsl, hab⟩ := hv.commitTopSwap_owner_maps ha1
  obtain ⟨_, hK, _, hn, hq, hr, hhd, hac, htr, _, _, _, _, _, _, htsa⟩ := hf
  have hK_pos := hv.K_pos
  have hacur : ∀ b, bp.commitTopSwap.actCur b = bp.actCur b :=
    fun b => actCur_of_eq hK (congrFun hac b)
  have hacur_f : ∀ b, ({ bp with topSwapCur := bp.K } : BlockPoolState).actCur b = bp.actCur b :=
    fun _ => rfl
  have heff' : ∀ P o, bp.commitTopSwap.effBlk P o = P := fun P o => by
    unfold effBlk; rw [htsa]; simp
  have heff_f : ∀ P o, o < bp.K → ({ bp with topSwapCur := bp.K } : BlockPoolState).effBlk P o =
      Equiv.swap bp.topSwapSrc bp.topSwapDst P :=
    fun P o ho => by unfold effBlk; simp [ha1, ho]
  refine ⟨hn, fun b' => by unfold bktCount; rw [hq, hK, hr], fun b' hb' loc' hloc' => ?_⟩
  unfold toPhys; dsimp only; rw [hq, hK, hacur, hacur_f, hhd, htr]
  by_cases h1 : loc' < bp.q b' * bp.K
  · rw [ite_eq_left h1, ite_eq_left h1, heff', heff_f _ _ (Nat.mod_lt loc' hK_pos),
      hsl b' hb' (loc' / bp.K) ((Nat.div_lt_iff_lt_mul hK_pos).mpr h1)]
  · rw [ite_eq_right h1, ite_eq_right h1]
    set k := loc' - bp.q b' * bp.K
    by_cases h2 : k < bp.actCur b'
    · have hkK : k < bp.K := h2.trans_le (actCur_le_K (hv.bkt_bounds b' hb').2.2.2.1)
      rw [ite_eq_left h2, ite_eq_left h2, heff', heff_f _ _ hkK,
        hab b' hb' (actCode_ne_zero_of_lt_actCur h2)]
    · rw [ite_eq_right h2, ite_eq_right h2]
      have htf := hv.tail_fwd b' hb' k (Nat.le_of_not_lt h2) (by unfold bktCount at hloc'; omega)
      dsimp only at htf
      set t := bp.tailRing b' ((bp.head b' + k) % (6 * bp.K))
      have hP02 := htf.2.2.2.1.imp And.left (fun h => h.2.1)
      have htb_t : bp.commitTopSwap.tbPhysBlk (t / bp.K) =
          Equiv.swap bp.topSwapSrc bp.topSwapDst (bp.tbPhysBlk (t / bp.K)) := by
        have h := htb (bp.tbPhysBlk (t / bp.K)) htf.2.1 hP02
        rwa [htf.2.2.1] at h
      unfold physOfTail; dsimp only
      rw [hK, heff', heff_f _ _ (Nat.mod_lt t hK_pos), htb_t]

private theorem CoreValid.topSwap_mid_toPhys {bp : BlockPoolState} (hv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) {α : Type*} (arr : ℕ → α)
    {b' loc' : ℕ} (hb' : b' < bp.M) :
    let sw : PhysSwap :=
      ⟨bp.topSwapSrc * bp.K + bp.topSwapCur, bp.topSwapDst * bp.K + bp.topSwapCur⟩
    sw.apply arr (({ bp with topSwapCur := bp.topSwapCur + 1 } : BlockPoolState).toPhys b' loc') =
      arr (bp.toPhys b' loc') := by
  have hK := hv.K_pos
  obtain ⟨hcur_lt, _, _, _, _⟩ := hv.topSwap_valid ha1
  set S := bp.topSwapSrc
  set D := bp.topSwapDst
  set cur := bp.topSwapCur
  set bp' : BlockPoolState := { bp with topSwapCur := cur + 1 }
  set sw : PhysSwap := ⟨S * bp.K + cur, D * bp.K + cur⟩
  have hstep : ∀ P off, off < bp.K →
      sw.apply arr (bp'.effBlk P off * bp.K + off) = arr (bp.effBlk P off * bp.K + off) :=
    fun P off hoff => by
      by_cases ho : off = cur
      · rw [ho]
        have he0 : bp.effBlk P cur = P := by unfold effBlk; simp [cur]
        have he1 : bp'.effBlk P cur = Equiv.swap S D P := by
          unfold effBlk; simp [bp', ha1, S, D]
        rw [he0, he1, Equiv.swap_apply_def]
        by_cases hS : P = S
        · rw [hS, ite_eq_left rfl]; exact PhysSwap.apply_p₂ sw arr
        · rw [ite_eq_right hS]
          by_cases hD : P = D
          · rw [hD, ite_eq_left rfl]; exact PhysSwap.apply_p₁ sw arr
          · rw [ite_eq_right hD]
            exact PhysSwap.apply_of_ne sw arr
              (fun h => hS (by
                have := congrArg (· / bp.K) h
                rwa [Nat.mul_add_div_of_lt _ hcur_lt, Nat.mul_add_div_of_lt _ hcur_lt] at this))
              (fun h => hD (by
                have := congrArg (· / bp.K) h
                rwa [Nat.mul_add_div_of_lt _ hcur_lt, Nat.mul_add_div_of_lt _ hcur_lt] at this))
      · have he_eq : bp'.effBlk P off = bp.effBlk P off := by
          unfold effBlk; simp [bp', ha1, cur, show off < cur + 1 ↔ off < cur by omega]
        rw [he_eq]
        exact PhysSwap.apply_of_ne sw arr
          (fun h => ho (by
            have := congrArg (· % bp.K) h
            rwa [Nat.mul_add_mod_of_lt hoff, Nat.mul_add_mod_of_lt hcur_lt] at this))
          (fun h => ho (by
            have := congrArg (· % bp.K) h
            rwa [Nat.mul_add_mod_of_lt hoff, Nat.mul_add_mod_of_lt hcur_lt] at this))
  change sw.apply arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')
  unfold toPhys; dsimp only
  rw [show bp'.q = bp.q from rfl, show bp'.K = bp.K from rfl, show bp'.slabOf = bp.slabOf from rfl,
    show bp'.actBlk = bp.actBlk from rfl, show bp'.head = bp.head from rfl,
    show bp'.tailRing = bp.tailRing from rfl, show bp'.actCur b' = bp.actCur b' from rfl]
  by_cases h1 : loc' < bp.q b' * bp.K
  · rw [ite_eq_left h1, ite_eq_left h1]; exact hstep _ _ (Nat.mod_lt loc' hK)
  · rw [ite_eq_right h1, ite_eq_right h1]
    set k := loc' - bp.q b' * bp.K
    by_cases h2 : k < bp.actCur b'
    · rw [ite_eq_left h2, ite_eq_left h2]
      exact hstep _ _ (h2.trans_le (actCur_le_K (hv.bkt_bounds b' hb').2.2.2.1))
    · rw [ite_eq_right h2, ite_eq_right h2]; unfold physOfTail
      exact hstep _ _ (Nat.mod_lt _ hK)

/-- `topSwapStepOne` preserves `CoreValid`, `nSide`, `bktCount`, swap index bounds `< nSide`, and
every live `(b', loc')` lookup across `applySwaps osw.toList`. -/
theorem CoreValid.topSwapStepOne_spec {bp : BlockPoolState} (hv : bp.CoreValid) :
    let (bp', osw) := bp.topSwapStepOne
    bp'.CoreValid ∧
    bp'.nSide = bp.nSide ∧
    (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have hn := bp.nSide_eq
  unfold topSwapStepOne
  by_cases ha0 : bp.topSwapAct = 0
  · rw [ite_eq_left ha0]
    exact ⟨hv, rfl, fun _ => rfl, fun _ h => by simp at h, fun _ _ _ _ _ => rfl⟩
  · rw [ite_eq_right ha0]
    have ha1 : bp.topSwapAct = 1 := by have := hv.topSwap_act_le; omega
    obtain ⟨hcur_lt, hS_lt, hD_lt, hD_tag0, hSD⟩ := hv.topSwap_valid ha1
    have hpS : bp.topSwapSrc * bp.K + bp.topSwapCur < bp.nSide :=
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hS_lt hcur_lt).trans_le (by omega)
    have hpD : bp.topSwapDst * bp.K + bp.topSwapCur < bp.nSide :=
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hD_lt hcur_lt).trans_le (by omega)
    by_cases hmid : bp.topSwapCur + 1 < bp.K
    · rw [ite_eq_left hmid]; dsimp only
      refine ⟨{ hv with topSwap_valid := fun _ => ⟨hmid, hS_lt, hD_lt, hD_tag0, hSD⟩ },
        rfl, fun _ => rfl, fun sw h => by injection h with he; rw [← he]; exact ⟨hpS, hpD⟩,
        fun arr b' loc' hb' _ => by
          simp only [Option.toList_some, applySwaps_cons, applySwaps_nil]
          exact hv.topSwap_mid_toPhys ha1 arr hb'⟩
    · rw [ite_eq_right hmid]; dsimp only
      obtain ⟨hn', hbc', htp_c⟩ := hv.commitTopSwap_toPhys ha1
      refine ⟨hv.commitTopSwap_coreValid ha1, hn', hbc',
        fun sw h => by injection h with he; rw [← he]; exact ⟨hpS, hpD⟩,
        fun arr b' loc' hb' hloc' => by
          simp only [Option.toList_some, applySwaps_cons, applySwaps_nil]
          rw [htp_c b' hb' loc' hloc', show ({ bp with topSwapCur := bp.K } : BlockPoolState) =
            { bp with topSwapCur := bp.topSwapCur + 1 } by congr 1; omega]
          exact hv.topSwap_mid_toPhys ha1 arr hb'⟩

/-- `topCleanOne` preserves `CoreValid`, `nSide`, `bktCount`, swap index bounds `< nSide`, and every
live `(b', loc')` lookup across `applySwaps osw.toList`. -/
theorem CoreValid.topCleanOne_spec {bp : BlockPoolState} (hv : bp.CoreValid)
    (hprom_q : ∀ b < bp.M, bp.actCode b = bp.K → bp.q b < bp.maxSlabs) :
    let (bp', osw) := bp.topCleanOne
    bp'.CoreValid ∧
    bp'.nSide = bp.nSide ∧
    (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have hK := hv.K_pos
  unfold topCleanOne
  by_cases hlt2 : bp.bFull < 2
  · rw [ite_eq_left hlt2]
    exact ⟨hv, rfl, fun _ => rfl, fun _ h => by simp at h, fun _ _ _ _ _ => rfl⟩
  · rw [ite_eq_right hlt2]; dsimp only
    set P := bp.bFull - 2
    by_cases ha1 : bp.topSwapAct = 1
    · rw [ite_eq_left ha1]; split_ifs
      · exact hv.topSwapStepOne_spec
      · exact ⟨hv, rfl, fun _ => rfl, fun _ h => by simp at h, fun _ _ _ _ _ => rfl⟩
    · rw [ite_eq_right ha1]
      by_cases ht0 : bp.blkTag P = 0
      · rw [ite_eq_left ht0]
        exact ⟨hv, rfl, fun _ => rfl, fun _ h => by simp at h, fun _ _ _ _ _ => rfl⟩
      · rw [ite_eq_right ht0]
        by_cases ht2 : bp.blkTag P = 2
        · rw [ite_eq_left ht2]
          obtain ⟨hb_m, _, _⟩ := hv.act_bwd P (by omega) ht2
          exact hv.actStepOne_spec hb_m (hprom_q _ hb_m)
        · rw [ite_eq_right ht2]
          by_cases h3 : 3 ≤ bp.unresLen
          · rw [ite_eq_left h3]
            obtain ⟨_, hidx_lt, hD_add3⟩ := hv.findTopSwapIdx_spec h3
            obtain ⟨hD_lt, hD_tag0, _⟩ := hv.unres_fwd bp.findTopSwapIdx hidx_lt
            set bp_s : BlockPoolState :=
              { bp with
                topSwapAct := 1
                topSwapSrc := P
                topSwapDst := bp.unresStack bp.findTopSwapIdx
                topSwapCur := 0 }
            have hv_s : bp_s.CoreValid :=
              { hv with
                topSwap_act_le := le_rfl
                topSwap_valid := fun _ =>
                  ⟨hK, show P < bp.bFull by omega, hD_lt, hD_tag0,
                    show P ≠ bp.unresStack bp.findTopSwapIdx by omega⟩ }
            have htp_s : ∀ b' loc', bp_s.toPhys b' loc' = bp.toPhys b' loc' := fun b' loc' => by
              have heff_s : ∀ E o, bp_s.effBlk E o = bp.effBlk E o := fun E o => by
                unfold effBlk; simp [bp_s, ha1]
              unfold toPhys physOfTail; dsimp only
              simp only [bp_s, actCur, heff_s]; rfl
            have hspec := hv_s.topSwapStepOne_spec
            rcases hstep : bp_s.topSwapStepOne with ⟨bp', osw⟩
            rw [hstep] at hspec
            obtain ⟨hcv', hn', hbc', hsw', harr'⟩ := hspec
            exact ⟨hcv', hn', hbc', hsw', fun arr b' loc' hb' hloc' =>
              (harr' arr b' loc' hb' hloc').trans (congrArg arr (htp_s b' loc'))⟩
          · rw [ite_eq_right h3]
            exact ⟨hv, rfl, fun _ => rfl, fun _ h => by simp at h, fun _ _ _ _ _ => rfl⟩

end BlockPoolState

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
