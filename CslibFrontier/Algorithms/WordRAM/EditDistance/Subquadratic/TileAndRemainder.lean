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
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Phases 6–8 Verification: Block Lookup Sweep, Unpacking `H`, Remainder Rows, and Final Sum

Verifies the three execution phases following block packing and `H` initialization:

* `exec_tileBlocksCode`: evaluates the `P × Q` block grid via `O(1)` lookups into `tableH` and
  `tableV` (`19 · P · Q + 9m + 3` instructions).
* `exec_unpackHCode`: unpacks all `Q` base-`3` horizontal difference blocks into `HRow` using
  `exec_unpackBase3Digits`.
* `exec_remainderAndSumCode`: sweeps the `< t` remaining source rows and sums the final shifted
  horizontal differences into `regAns = editDist Costs.unit I.src I.tgt`.

## Main definitions

* `Cslib.Algorithms.WordRAM.EditDistance.tileHCode`: base-`3` packed horizontal difference block
  at block coordinates `(p, q)`.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.exec_tileBlocksCode`
* `Cslib.Algorithms.WordRAM.EditDistance.exec_unpackHCode`
* `Cslib.Algorithms.WordRAM.EditDistance.exec_remainderAndSumCode`
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open Cslib.Algorithms.Lean.EditDistance
open Cslib.BitString
open Cslib.WordRAM
open FourRussiansTiling
open FourRussiansReg
open FourRussiansCode

attribute [local wram_arith] baseBufHAddr baseTHAddr baseTVAddr baseUAddr baseVAddr baseHAddr
  baseHRowAddr memEndAddr workspaceBound

/-- Base-`3` packed horizontal shifted-difference block at block row `p` and column block `q`. -/
def tileHCode (I : FinAlphabetInstance) (p q : ℕ) : ℕ :=
  let t := blockSize I.sigma I.src.length I.tgt.length
  let yPad := padTarget I.sigma I.sigma_pos t I.tgt
  packRadix 3 t fun c => if c < t then horizDiff I.src yPad (p * t) (q * t + c) else 0

private def tileVCode (I : FinAlphabetInstance) (p q : ℕ) : ℕ :=
  let t := blockSize I.sigma I.src.length I.tgt.length
  let yPad := padTarget I.sigma I.sigma_pos t I.tgt
  packRadix 3 t fun r => if r < t then vertDiff I.src yPad (p * t + r) (q * t) else 0

private theorem tileHCode_lt (I : FinAlphabetInstance) (p q : ℕ) :
    tileHCode I p q < 3 ^ blockSize I.sigma I.src.length I.tgt.length :=
  packRadix_lt _ fun c hc => by
    rw [ite_eq_left hc]
    have := horizDiff_le_two I.src
      (padTarget I.sigma I.sigma_pos (blockSize I.sigma I.src.length I.tgt.length) I.tgt)
      (p * blockSize I.sigma I.src.length I.tgt.length)
      (q * blockSize I.sigma I.src.length I.tgt.length + c)
    omega

private theorem tileVCode_lt (I : FinAlphabetInstance) (p q : ℕ) :
    tileVCode I p q < 3 ^ blockSize I.sigma I.src.length I.tgt.length :=
  packRadix_lt _ fun r hr => by
    rw [ite_eq_left hr]
    have := vertDiff_le_two I.src
      (padTarget I.sigma I.sigma_pos (blockSize I.sigma I.src.length I.tgt.length) I.tgt)
      (p * blockSize I.sigma I.src.length I.tgt.length + r)
      (q * blockSize I.sigma I.src.length I.tgt.length)
    omega

private theorem encodedBlock_eq_rowDiffs (I : FinAlphabetInstance) {p q : ℕ}
    (hp : p < I.src.length / blockSize I.sigma I.src.length I.tgt.length)
    (hq : q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length) :
    let σ := I.sigma
    let hσ := I.sigma_pos
    let t := blockSize σ I.src.length I.tgt.length
    encodedBlockHOut σ hσ t (srcBlockCode I p) (tgtBlockCode I q)
        (tileHCode I p q) (tileVCode I p q) = tileHCode I (p + 1) q ∧
      encodedBlockVOut σ hσ t (srcBlockCode I p) (tgtBlockCode I q)
        (tileHCode I p q) (tileVCode I p q) = tileVCode I p (q + 1) := by
  dsimp only
  set t := blockSize I.sigma I.src.length I.tgt.length
  set yPad := padTarget I.sigma I.sigma_pos t I.tgt
  have ht_pos : 1 ≤ t := blockSize_pos I.sigma I.src.length I.tgt.length
  have hpi : p * t + t ≤ I.src.length := by stride_omega
  have hqj : q * t + t ≤ yPad.length := by
    rw [length_padTarget I.sigma_pos ht_pos I.tgt]
    stride_omega
  have hu : ∀ r : Fin t,
      decodeSym I.sigma I.sigma_pos (srcBlockCode I p) r = I.src[p * t + r.val]'(by omega) := by
    intro r
    apply Fin.ext
    dsimp only [decodeSym, decodeRadix, srcBlockCode, blockWordCode]
    rw [packRadix_field _ (fun i _ => by
      split_ifs with h
      · exact (I.src[p * t + i]'h).isLt
      · exact I.sigma_pos) r.isLt, dite_eq_left (by
        dsimp only [t] at hpi ⊢
        omega)]
  have hv : ∀ c : Fin t,
      decodeSym I.sigma I.sigma_pos (tgtBlockCode I q) c = yPad[q * t + c.val]'(by omega) := by
    intro c
    apply Fin.ext
    dsimp only [decodeSym, decodeRadix, tgtBlockCode, blockWordCode]
    rw [packRadix_field _ (fun i _ => by
      split_ifs with h
      · exact (I.tgt[q * t + i]'h).isLt
      · exact I.sigma_pos) c.isLt,
      padTarget_getElem I.sigma_pos I.tgt (by
        dsimp only [t, yPad] at hqj ⊢
        omega)]
    by_cases hlt : q * t + c.val < I.tgt.length
    · rw [dite_eq_left hlt, dite_eq_left hlt]
    · rw [dite_eq_right hlt, dite_eq_right hlt]
  have hh : ∀ c : Fin t, decodeDiff (tileHCode I p q) c =
      horizDiff I.src yPad (p * t) (q * t + c.val) := fun c =>
    decodeDiff_packRadix_if (fun k => horizDiff I.src yPad (p * t) (q * t + k))
      (fun k _ => horizDiff_le_two _ _ _ _) c.isLt
  have hvi : ∀ r : Fin t, decodeDiff (tileVCode I p q) r =
      vertDiff I.src yPad (p * t + r.val) (q * t) := fun r =>
    decodeDiff_packRadix_if (fun k => vertDiff I.src yPad (p * t + k) (q * t))
      (fun k _ => vertDiff_le_two _ _ _ _) r.isLt
  obtain ⟨hH, hV⟩ := blockTransition_eq_diffs (x := I.src) (y := yPad) hpi hqj _ _ hu hv _ _ hh hvi
  refine ⟨?_, ?_⟩
  · conv_lhs => dsimp only [encodedBlockHOut]
    conv_rhs => dsimp only [tileHCode]
    change (∑ c ∈ Finset.range t, _) = (∑ c ∈ Finset.range t, _)
    refine Finset.sum_congr rfl fun c hc => ?_
    have hct : c < t := Finset.mem_range.mp hc
    dsimp only
    rw [dite_eq_left hct, ite_eq_left hct, hH ⟨c, hct⟩, show p * t + t = (p + 1) * t by ring]
  · conv_lhs => dsimp only [encodedBlockVOut]
    conv_rhs => dsimp only [tileVCode]
    change (∑ r ∈ Finset.range t, _) = (∑ r ∈ Finset.range t, _)
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrt : r < t := Finset.mem_range.mp hr
    dsimp only
    rw [dite_eq_left hrt, ite_eq_left hrt, hV ⟨r, hrt⟩, show q * t + t = (q + 1) * t by ring]

private theorem exec_tileInnerBody {w p q : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    (hp : p < I.src.length / blockSize I.sigma I.src.length I.tgt.length)
    (hq : q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length)
    {x st' : Data 38} (hqlay : LayoutRegs I.sigma I.src.length I.tgt.length st')
    (hqU : st'.regs rRemU = srcBlockCode I p)
    (hqVIn : st'.regs rRemVIn = tileVCode I p q)
    (hq_eq : st'.regs rRow = q)
    (htab : TablesLoaded I.sigma I.sigma_pos I.src.length I.tgt.length x.mem)
    (hv : ∀ q' < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      x.mem (baseVAddr I.sigma I.src.length I.tgt.length + q') = tgtBlockCode I q')
    (hqlow : ∀ a < baseHAddr I.sigma I.src.length I.tgt.length, st'.mem a = x.mem a)
    (hqH : ∀ q' < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      st'.mem (baseHAddr I.sigma I.src.length I.tgt.length + q') =
        if q' < q then tileHCode I (p + 1) q' else tileHCode I p q') :
    let σ := I.sigma
    let m := I.src.length
    let n := I.tgt.length
    let t := blockSize σ m n
    let Q := colBlocks t n
    ∃ z, ExecWithin w tileInnerBody st' z 17 ∧
      z.regs rRemVIn = tileVCode I p (q + 1) ∧
      (∀ a < baseHAddr σ m n, z.mem a = x.mem a) ∧
      (∀ q' < Q, z.mem (baseHAddr σ m n + q') =
        if q' < q + 1 then tileHCode I (p + 1) q' else tileHCode I p q') ∧
      z.regs rRow = q + 1 := by
  set m := I.src.length
  set n := I.tgt.length
  set t := blockSize I.sigma m n
  set Q := colBlocks t n
  set S := tableSize I.sigma m n
  have hfitS : Fits w S := fits_tableSize hw
  have hws := hw
  dsimp only [FinAlphabetInstance.FitsWidth] at hws
  have := baseTHAddr_add_S_le I.sigma m n
  have := baseTVAddr_add_S_le I.sigma m n
  have := baseVAddr_add_Q_le I.sigma m n
  have := baseHAddr_add_Q_le I.sigma m n
  have hhCode_lt : tileHCode I p q < 3 ^ t := tileHCode_lt I p q
  have hvCode_lt : tileVCode I p q < 3 ^ t := tileVCode_lt I p q
  have hreadV : st'.mem (baseVAddr I.sigma m n + q) = tgtBlockCode I q := by
    rw [hqlow _ (by wram_omega)]
    exact hv q hq
  have hreadH : st'.mem (baseHAddr I.sigma m n + q) = tileHCode I p q := by
    simpa only [Nat.lt_irrefl, ↓reduceIte] using hqH q hq
  let fidx := flatBlockIdx I.sigma t (srcBlockCode I p) (tgtBlockCode I q)
    (tileHCode I p q) (tileVCode I p q)
  have hfidx_lt : fidx < S :=
    flatBlockIdx_lt (srcBlockCode_lt I p) (tgtBlockCode_lt I q) hhCode_lt hvCode_lt
  have hreadTab := htab (srcBlockCode I p) (tgtBlockCode I q) (tileHCode I p q) (tileVCode I p q)
    (srcBlockCode_lt I p) (tgtBlockCode_lt I q) hhCode_lt hvCode_lt
  have hreadTH : st'.mem (baseTHAddr I.sigma m n + fidx) = tileHCode I (p + 1) q := by
    rw [hqlow _ (by wram_omega), hreadTab.1]
    exact (encodedBlock_eq_rowDiffs I hp hq).1
  have hreadTV : st'.mem (baseTVAddr I.sigma m n + fidx) = tileVCode I p (q + 1) := by
    rw [hqlow _ (by wram_omega), hreadTab.2]
    exact (encodedBlock_eq_rowDiffs I hp hq).2
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := flatBlockIdx_prefix_le I.sigma t (srcBlockCode I p)
    (tgtBlockCode I q) (tileHCode I p q) (tileVCode I p q)
  have hfidx_eq :
      ((srcBlockCode I p * I.sigma ^ blockSize I.sigma m n + tgtBlockCode I q) *
        3 ^ blockSize I.sigma m n + tileHCode I p q) *
        3 ^ blockSize I.sigma m n + tileVCode I p q = fidx := rfl
  wram_exec * [tileInnerBody, hqlay.one, hqlay.rp3, hqlay.rps, hqlay.baseV, hqlay.baseH,
    hqlay.baseTH, hqlay.baseTV, hqU, hqVIn, hq_eq, hreadV, hreadH, hfidx_eq, hreadTH, hreadTV]
  refine ⟨by wram_simp, fun a ha => ?_, fun q' hq' => ?_, by wram_simp⟩
  · wram_simp [Data.write_mem]
    update_simp
    exact hqlow a ha
  · wram_simp [Data.write_mem]
    by_cases hqq : q' = q
    · subst hqq
      update_simp
    · update_simp
      rw [hqH q' hq']
      exact if_congr (by omega) rfl rfl

private theorem exec_tileInnerLoop {w p : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    (hp : p < I.src.length / blockSize I.sigma I.src.length I.tgt.length)
    {x st : Data 38} (hslay : LayoutRegs I.sigma I.src.length I.tgt.length st)
    (hp_eq : st.regs rIdx = p)
    (htab : TablesLoaded I.sigma I.sigma_pos I.src.length I.tgt.length x.mem)
    (hu : ∀ p' < I.src.length / blockSize I.sigma I.src.length I.tgt.length,
      x.mem (baseUAddr I.sigma I.src.length I.tgt.length + p') = srcBlockCode I p')
    (hv : ∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      x.mem (baseVAddr I.sigma I.src.length I.tgt.length + q) = tgtBlockCode I q)
    (hslow : ∀ a < baseHAddr I.sigma I.src.length I.tgt.length, st.mem a = x.mem a)
    (hsh : ∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      st.mem (baseHAddr I.sigma I.src.length I.tgt.length + q) = tileHCode I p q) :
    let σ := I.sigma
    let m := I.src.length
    let n := I.tgt.length
    let t := blockSize σ m n
    let Q := colBlocks t n
    ∃ y, ExecWithin w tileOuterBody st y (19 * Q + 7) ∧
      y.regs rIdx = p + 1 ∧
      (∀ a < baseHAddr σ m n, y.mem a = x.mem a) ∧
      (∀ q < Q, y.mem (baseHAddr σ m n + q) = tileHCode I (p + 1) q) := by
  set m := I.src.length
  set n := I.tgt.length
  set t := blockSize I.sigma m n
  set P := m / t
  set Q := colBlocks t n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hw
  have hws := hw
  dsimp only [FinAlphabetInstance.FitsWidth] at hws
  have := baseUAddr_add_P_le I.sigma m n
  have hreadU : st.mem (baseUAddr I.sigma m n + p) = srcBlockCode I p := by
    rw [hslow _ (by wram_omega)]
    exact hu p hp
  have hv0_eq : 3 ^ t - 1 = tileVCode I p 0 := by
    dsimp only [tileVCode]
    rw [← packRadix_allTwos t]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrt : r < t := Finset.mem_range.mp hr
    dsimp only
    rw [ite_eq_left hrt, zero_mul]
    have hlt_m : p * t + r < m := by stride_omega
    rw [vertDiff_zero_right hlt_m]
  let Pin (q : ℕ) (st' : Data 38) : Prop :=
    st'.regs rRemVIn = tileVCode I p q ∧
    (∀ a < baseHAddr I.sigma m n, st'.mem a = x.mem a) ∧
    (∀ q' < Q, st'.mem (baseHAddr I.sigma m n + q') =
      if q' < q then tileHCode I (p + 1) q' else tileHCode I p q')
  refine WP.exists_execWithin ?_
  wram_exec * [tileOuterBody, hslay.baseU, hslay.rp3, hslay.one, hp_eq, hreadU]
  refine WP.loop_count (N := Q) (T := 17) Pin (by decide) (by wram_simp [hslay.rq, Q, t])
    (by wram_simp [Nat.zero_le])
    ⟨by
      wram_simp
      exact hv0_eq, hslow,
      fun q' hq' => by wram_simp [Nat.not_lt_zero, hsh q' hq']⟩ ?_ ?_
  · intro q hq _ _ hq_eq ⟨hqVIn, hqlow, hqH⟩
    wram_simp at hq_eq hqVIn hqlow hqH
    wram_call (exec_tileInnerBody I hw hp hq (by struct_frame hslay) (by wram_simp)
        (by wram_simp [hqVIn]) (by wram_simp [hq_eq]) htab hv
        (by update_simp using hqlow) (by update_simp using hqH))
      framed with v₁ m₁ ⟨hv₁, hlow₁, hH₁, hq₁⟩
    exact ⟨by wram_simp [hq₁], by wram_simp [hv₁], by update_simp using hlow₁,
      by update_simp using hH₁⟩
  · intro _ _ _ ⟨_, hs2_low, hs2_H⟩
    wram_simp at hs2_low hs2_H
    wram_exec * [hslay.one, hp_eq]
    refine ⟨?_, by wram_simp, fun a ha => by wram_simp [hs2_low a ha], fun q' hq' => ?_⟩
    · wram_simp
      linarith
    · wram_simp
      dsimp only [Q, t] at hs2_H
      simpa only [hq', ↓reduceIte] using hs2_H q' hq'

/-- Phase 6 execution: `tileBlocksCode` evaluates the `P × Q` block grid via table lookups. -/
theorem exec_tileBlocksCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    {x : Data 38} (hlay : LayoutRegs I.sigma I.src.length I.tgt.length x)
    (htab : TablesLoaded I.sigma I.sigma_pos I.src.length I.tgt.length x.mem)
    (hu : ∀ p < I.src.length / blockSize I.sigma I.src.length I.tgt.length,
      x.mem (baseUAddr I.sigma I.src.length I.tgt.length + p) = srcBlockCode I p)
    (hv : ∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      x.mem (baseVAddr I.sigma I.src.length I.tgt.length + q) = tgtBlockCode I q)
    (hh0 : ∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      x.mem (baseHAddr I.sigma I.src.length I.tgt.length + q) =
        3 ^ blockSize I.sigma I.src.length I.tgt.length - 1) :
    ∃ y, ExecWithin w tileBlocksCode x y
        (19 * (I.src.length / blockSize I.sigma I.src.length I.tgt.length) *
          colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length +
          9 * I.src.length + 3) ∧
      LayoutRegs I.sigma I.src.length I.tgt.length y ∧
      (∀ a < baseHAddr I.sigma I.src.length I.tgt.length, y.mem a = x.mem a) ∧
      (∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
        y.mem (baseHAddr I.sigma I.src.length I.tgt.length + q) =
          tileHCode I (I.src.length / blockSize I.sigma I.src.length I.tgt.length) q) := by
  let σ := I.sigma
  let m := I.src.length
  let n := I.tgt.length
  let t := blockSize σ m n
  let P := m / t
  let Q := colBlocks t n
  let yPad := padTarget σ I.sigma_pos t I.tgt
  have ht_pos : 1 ≤ t := blockSize_pos σ m n
  let Pinv (p : ℕ) (st : Data 38) : Prop :=
    (∀ a < baseHAddr σ m n, st.mem a = x.mem a) ∧
    (∀ q < Q, st.mem (baseHAddr σ m n + q) = tileHCode I p q)
  refine WP.exists_execWithin ?_
  wram_exec * [tileBlocksCode]
  refine WP.loop_count (N := P) (T := 19 * Q + 7) Pinv (by decide)
    (by wram_simp [hlay.rp, P, t, σ, m, n])
    (by wram_simp [Nat.zero_le])
    ⟨fun _ _ => rfl, fun q hq => by
      wram_simp [tileHCode]
      rw [hh0 q hq, ← packRadix_allTwos t]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hct : c < t := Finset.mem_range.mp hc
      dsimp only
      rw [ite_eq_left hct, zero_mul]
      have hlt_y : q * t + c < yPad.length := by
        rw [length_padTarget I.sigma_pos ht_pos I.tgt]
        stride_omega
      rw [horizDiff_zero_left hlt_y]⟩ ?_ ?_
  · intro p hp _ _ hp_eq ⟨hslow, hsh⟩
    wram_simp at hp_eq hslow hsh
    wram_call (exec_tileInnerLoop I hw hp (by struct_frame hlay) (by wram_simp [hp_eq]) htab hu hv
        (by update_simp using hslow) (by update_simp using hsh))
      framed with v₁ m₁ ⟨hp₁, hlow₁, hH₁⟩
    exact ⟨le_rfl, by wram_simp [hp₁], by update_simp using hlow₁, by update_simp using hH₁⟩
  · intro _ _ _ ⟨hylow, hyH⟩
    have hstep : 1 + (P * (19 * Q + 7 + 2) + 2) ≤ 19 * P * Q + 9 * m + 3 := by
      have hP : P ≤ m := Nat.div_le_self m t
      nlinarith
    refine ⟨?_, by struct_frame hlay, hylow, hyH⟩
    wram_simp
    change P * (19 * Q + 7 + 2) ≤ 19 * P * Q + 9 * m
    linarith [hstep]

/-- Phase 7 execution: `unpackHCode` unpacks all `Q` packed difference blocks into `HRow`. -/
theorem exec_unpackHCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    {x : Data 38} (hlay : LayoutRegs I.sigma I.src.length I.tgt.length x)
    (hh : ∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      x.mem (baseHAddr I.sigma I.src.length I.tgt.length + q) =
        tileHCode I (I.src.length / blockSize I.sigma I.src.length I.tgt.length) q) :
    ∃ y, ExecWithin w unpackHCode x y (8 * I.src.length + 25 * I.tgt.length + 19) ∧
      LayoutRegs I.sigma I.src.length I.tgt.length y ∧
      (∀ a < baseHRowAddr I.sigma I.src.length I.tgt.length, y.mem a = x.mem a) ∧
      (∀ j < I.tgt.length, y.mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j) =
        horizDiff I.src I.tgt
          (I.src.length / blockSize I.sigma I.src.length I.tgt.length *
            blockSize I.sigma I.src.length I.tgt.length) j) := by
  have hws := hw
  dsimp only [FinAlphabetInstance.FitsWidth, workspaceBound] at hws
  let t := blockSize I.sigma I.src.length I.tgt.length
  let P := I.src.length / t
  let Q := colBlocks t I.tgt.length
  let yPad := padTarget I.sigma I.sigma_pos t I.tgt
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hw
  have hfitT : Fits w t := fits_blockSize hw
  have hfitQt : Fits w (Q * t) := fits_colBlocks_mul hw
  have := baseHAddr_add_Q_le I.sigma I.src.length I.tgt.length
  have := baseHRowAddr_add_Qt_le I.sigma I.src.length I.tgt.length
  let Pinv (q : ℕ) (st : Data 38) : Prop :=
    (∀ a < baseHRowAddr I.sigma I.src.length I.tgt.length, st.mem a = x.mem a) ∧
    (∀ j < q * t, st.mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j) =
      horizDiff I.src yPad (P * t) j)
  refine WP.exists_execWithin ?_
  wram_exec * [unpackHCode]
  refine WP.loop_count (N := Q) (T := 8 * t + 7) Pinv (by decide)
    (by wram_simp [hlay.rq, Q, t]) (by wram_simp [Nat.zero_le])
    ⟨fun _ _ => rfl, fun _ hj => by simp at hj⟩ ?_ ?_
  · intro q hq _ mem hq_eq ⟨hslow, hsrow⟩
    wram_simp at hq_eq hslow hsrow
    have hqt_le : q * t + t ≤ Q * t := by stride_omega
    have hreadH : mem (baseHAddr I.sigma I.src.length I.tgt.length + q) = tileHCode I P q := by
      rw [hslow _ (by wram_omega)]
      exact hh q hq
    wram_exec * [unpackHBody, hlay.baseH, hlay.rt, hq_eq, hreadH]
    wram_call (exec_unpackBase3Digits (σ := I.sigma) (m := I.src.length) (n := I.tgt.length)
        (code := tileHCode I P q)
        (dstBase := baseHRowAddr I.sigma I.src.length I.tgt.length + q * t)
        (B := 6) (body := unpackHInnerBody) (by decide)
        (by struct_frame hlay) (by wram_simp) (by wram_simp)
        (fun k hk st hfr hk_eq hsrem => by
          have h1 : st.regs rOne = 1 := (hfr rOne (by decide)).trans (by wram_simp [hlay.one])
          have h3 : st.regs rThree = 3 := (hfr rThree (by decide)).trans (by wram_simp [hlay.three])
          have hbase : st.regs rBaseHRow = baseHRowAddr I.sigma I.src.length I.tgt.length :=
            (hfr rBaseHRow (by decide)).trans (by wram_simp [hlay.baseHRow])
          have hrow : st.regs rRow = q * t := (hfr rRow (by decide)).trans (by wram_simp [t])
          have := tileHCode_lt I P q
          have : tileHCode I P q / 3 ^ k / 3 ≤ tileHCode I P q :=
            (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
          wram_exec * [unpackHInnerBody, h1, h3, hbase, hrow, hsrem, hk_eq]
          refine ⟨by wram_simp, by wram_simp [Nat.div_div_eq_div_mul, ← pow_succ], ?_⟩
          wram_simp [decodeRadix, Nat.add_assoc]))
      framed with v₂ m₂ ⟨hdig₂, hout₂⟩
    have : q + 1 ≤ Q * t :=
      le_trans hq (Nat.le_mul_of_pos_right Q (blockSize_pos I.sigma I.src.length I.tgt.length))
    wram_exec * [hlay.one, hq_eq]
    refine ⟨by wram_simp, fun a ha => by
        wram_simp
        exact (hout₂ a (by omega)).trans (hslow a ha), fun j hj => ?_⟩
    wram_simp
    by_cases hlt : j < q * t
    · exact (hout₂ _ (by omega)).trans (hsrow j hlt)
    · have hc : j - q * t < t := by
        rw [Nat.add_mul, one_mul] at hj
        omega
      have hidx : baseHRowAddr I.sigma I.src.length I.tgt.length + j =
          baseHRowAddr I.sigma I.src.length I.tgt.length + q * t + (j - q * t) := by omega
      rw [hidx, hdig₂ ⟨j - q * t, hc⟩]
      have hdec := decodeDiff_packRadix_if
        (fun c => horizDiff I.src yPad (P * t) (q * t + c))
        (fun c _ => horizDiff_le_two _ _ _ _) hc
      simpa only [decodeDiff, tileHCode, P, t, yPad, show q * t + (j - q * t) = j by omega]
        using hdec
  · intro _ _ _ ⟨hylow, hyrow⟩
    have hstep : 1 + (Q * (8 * t + 7 + 2) + 2) ≤ 8 * I.src.length + 25 * I.tgt.length + 19 :=
      colBlocks_loop_steps_le (σ := I.sigma) (m := I.src.length) (n := I.tgt.length)
        (a := 8) (b := 9)
    refine ⟨?_, by struct_frame hlay, hylow, fun j hj => ?_⟩
    · wram_simp
      linarith [hstep]
    · rw [hyrow j (lt_of_lt_of_le hj (le_colBlocks_mul (blockSize_pos I.sigma _ _)))]
      exact horizDiff_padTarget I.sigma_pos I.src I.tgt hj

private theorem exec_remOuterBody {w i : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    (hi : i < I.src.length) {x st : Data 38}
    (hslay : LayoutRegs I.sigma I.src.length I.tgt.length st) (hi_eq : st.regs rIdx = i)
    (hxmem : ∀ i' (hi' : i' < I.src.length), x.mem (4 + i') = (I.src[i']'hi').val)
    (hymem : ∀ j (hj : j < I.tgt.length), x.mem (4 + I.src.length + j) = (I.tgt[j]'hj).val)
    (hslow : ∀ a < baseHRowAddr I.sigma I.src.length I.tgt.length, st.mem a = x.mem a)
    (hsrow : ∀ j < I.tgt.length, st.mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j) =
      horizDiff I.src I.tgt i j) :
    ∃ y, ExecWithin w remOuterBody st y (21 * I.tgt.length + 7) ∧
      y.regs rIdx = i + 1 ∧
      (∀ a < baseHRowAddr I.sigma I.src.length I.tgt.length, y.mem a = x.mem a) ∧
      (∀ j < I.tgt.length, y.mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j) =
        horizDiff I.src I.tgt (i + 1) j) := by
  have hws := hw
  dsimp only [FinAlphabetInstance.FitsWidth, workspaceBound] at hws
  have hn_le_Qt : I.tgt.length ≤ colBlocks (blockSize I.sigma I.src.length I.tgt.length)
      I.tgt.length * blockSize I.sigma I.src.length I.tgt.length :=
    le_colBlocks_mul (blockSize_pos I.sigma I.src.length I.tgt.length)
  have := baseHRowAddr_add_Qt_le I.sigma I.src.length I.tgt.length
  have hreadX : st.mem (4 + i) = (I.src[i]'hi).val := by
    rw [hslow _ (by wram_omega [Nat.zero_le (I.src.length /
      blockSize I.sigma I.src.length I.tgt.length)])]
    exact hxmem i hi
  let Pin (j : ℕ) (st' : Data 38) : Prop :=
    st'.regs rVCur = vertDiff I.src I.tgt i j ∧
    (∀ a < baseHRowAddr I.sigma I.src.length I.tgt.length, st'.mem a = x.mem a) ∧
    (∀ j' < I.tgt.length, st'.mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j') =
      if j' < j then horizDiff I.src I.tgt (i + 1) j' else horizDiff I.src I.tgt i j')
  refine WP.exists_execWithin ?_
  wram_exec * [remOuterBody, hslay.baseX, hi_eq, hreadX]
  refine WP.loop_count (N := I.tgt.length) (T := 19) Pin (by decide) (by wram_simp [hslay.rn])
    (by wram_simp [Nat.zero_le])
    ⟨by wram_simp [vertDiff_zero_right hi], hslow,
      fun j' hj' => by wram_simp [Nat.not_lt_zero, hsrow j' hj']⟩ ?_ ?_
  · intro j hj _ mem hj_eq ⟨hqV, hqlow, hqrow⟩
    wram_simp at hj_eq hqV hqlow hqrow
    have hreadY : mem (4 + I.src.length + j) = (I.tgt[j]'hj).val := by
      rw [hqlow _ (by wram_omega [Nat.zero_le (I.src.length /
        blockSize I.sigma I.src.length I.tgt.length)])]
      exact hymem j hj
    have hreadH : mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j) =
        horizDiff I.src I.tgt i j := by
      simpa only [Nat.lt_irrefl, ↓reduceIte] using hqrow j hj
    wram_exec * [remInnerBody, hslay.baseY, hslay.baseHRow, hj_eq, hreadY, hreadH]
    wram_call (exec_cellStepCode (w := w) (by wram_simp [hslay.zero]) (by wram_simp [hslay.two])
        (by fits)) framed with v₁ m₁ ⟨hm₁, hv₁⟩
    wram_simp [hqV, hreadH] at hm₁ hv₁
    wram_exec * [hslay.one, hj_eq]
    have hdec : decide ((I.src[i]'hi).val = (I.tgt[j]'hj).val) =
        decide (I.src[i]'hi = I.tgt[j]'hj) :=
      decide_eq_decide.mpr Fin.ext_iff.symm
    refine ⟨by wram_simp, ?_, fun a ha => ?_, fun j' hj' => ?_⟩
    · wram_simp [hv₁, hdec]
      exact (vertDiff_succ_eq hi hj).symm
    · wram_simp [hm₁]
      update_simp
      exact hqlow a ha
    · wram_simp [hm₁, hdec]
      by_cases hjj : j' = j
      · subst hjj
        update_simp
        exact (horizDiff_succ_eq hi hj).symm
      · update_simp
        rw [hqrow j' hj']
        exact if_congr (by omega) rfl rfl
  · intro _ _ _ ⟨_, hs2_low, hs2_row⟩
    wram_simp at hs2_low hs2_row
    wram_exec * [hslay.one, hi_eq]
    exact ⟨by wram_simp, fun a ha => by wram_simp [hs2_low a ha], fun j' hj' => by
      wram_simp
      simpa only [hj', ↓reduceIte] using hs2_row j' hj'⟩

/-- Phase 8 execution: `remainderAndSumCode` sweeps the `< t` remainder rows and computes
`editDist Costs.unit I.src I.tgt` in `regAns`. -/
theorem exec_remainderAndSumCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    {x : Data 38} (hlay : LayoutRegs I.sigma I.src.length I.tgt.length x)
    (hxmem : ∀ i (hi : i < I.src.length), x.mem (4 + i) = (I.src[i]'hi).val)
    (hymem : ∀ j (hj : j < I.tgt.length), x.mem (4 + I.src.length + j) = (I.tgt[j]'hj).val)
    (hrow0 : ∀ j < I.tgt.length, x.mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j) =
      horizDiff I.src I.tgt
        (I.src.length / blockSize I.sigma I.src.length I.tgt.length *
          blockSize I.sigma I.src.length I.tgt.length) j) :
    ∃ y, ExecWithin w remainderAndSumCode x y
        (21 * blockSize I.sigma I.src.length I.tgt.length * I.tgt.length +
          9 * I.src.length + 15 * I.tgt.length + 28) ∧
      y.regs regAns = editDist Costs.unit I.src I.tgt := by
  have hws := hw
  dsimp only [FinAlphabetInstance.FitsWidth, workspaceBound] at hws
  let t := blockSize I.sigma I.src.length I.tgt.length
  let P := I.src.length / t
  have hPt_le : P * t ≤ I.src.length := Nat.div_mul_le_self I.src.length t
  have hrem_lt : I.src.length - P * t < t :=
    (Nat.sub_eq_of_eq_add' (Nat.div_add_mod' I.src.length t).symm).symm ▸
      Nat.mod_lt I.src.length (blockSize_pos I.sigma I.src.length I.tgt.length)
  have hn_le_Qt : I.tgt.length ≤ colBlocks t I.tgt.length * t :=
    le_colBlocks_mul (blockSize_pos I.sigma I.src.length I.tgt.length)
  have := baseHRowAddr_add_Qt_le I.sigma I.src.length I.tgt.length
  let Pout (i : ℕ) (st : Data 38) : Prop :=
    (∀ a < baseHRowAddr I.sigma I.src.length I.tgt.length, st.mem a = x.mem a) ∧
    (∀ j < I.tgt.length, st.mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j) =
      horizDiff I.src I.tgt i j)
  refine WP.exists_execWithin ?_
  wram_exec * [remainderAndSumCode, hlay.rp, hlay.rt]
  refine WP.loop_count (N := I.src.length) (T := 21 * I.tgt.length + 7) Pout (by decide)
    (by wram_simp [hlay.rm]) (by wram_simp [Nat.div_mul_le_self])
    ⟨fun _ _ => rfl, fun j hj => by wram_simp [hrow0 j hj]⟩ ?_ ?_
  · intro i hi _ _ hi_eq ⟨hslow, hsrow⟩
    wram_simp at hi_eq hslow hsrow
    wram_call (exec_remOuterBody I hw hi (by struct_frame hlay) (by wram_simp [hi_eq])
        hxmem hymem (by update_simp using hslow) (by update_simp using hsrow))
      framed with v₁ m₁ ⟨hi₁, hlow₁, hrow₁⟩
    exact ⟨le_rfl, by wram_simp [hi₁], by update_simp using hlow₁, by update_simp using hrow₁⟩
  · intro _ m₁ _ ⟨_, hx1_row⟩
    wram_simp at hx1_row
    wram_exec * [hlay.rm]
    let Psum (k : ℕ) (st : Data 38) : Prop :=
      st.mem = m₁ ∧
      st.regs rOutCode = I.src.length + ∑ j ∈ Finset.range k, horizDiff I.src I.tgt I.src.length j
    refine WP.loop_count (N := I.tgt.length) (T := 4) Psum (by decide) (by wram_simp [hlay.rn])
      (by wram_simp [Nat.zero_le])
      ⟨by wram_simp, by wram_simp [Finset.range_zero, Finset.sum_empty, Nat.add_zero]⟩ ?_ ?_
    · intro k hk _ _ hk_eq ⟨hsmem, hsout⟩
      wram_simp at hk_eq hsmem hsout
      have hread : m₁ (baseHRowAddr I.sigma I.src.length I.tgt.length + k) =
          horizDiff I.src I.tgt I.src.length k := hx1_row k hk
      have hsum_le : ∑ j ∈ Finset.range (k + 1), horizDiff I.src I.tgt I.src.length j ≤
          2 * I.tgt.length := by
        calc ∑ j ∈ Finset.range (k + 1), horizDiff I.src I.tgt I.src.length j
            ≤ ∑ _j ∈ Finset.range (k + 1), 2 :=
              Finset.sum_le_sum fun j _ => horizDiff_le_two I.src I.tgt I.src.length j
          _ = (k + 1) * 2 := by simp
          _ ≤ 2 * I.tgt.length := by omega
      have hfAdd : Fits w (I.src.length +
          ∑ j ∈ Finset.range k, horizDiff I.src I.tgt I.src.length j +
          horizDiff I.src I.tgt I.src.length k) := by
        rw [Nat.add_assoc, ← Finset.sum_range_succ]
        fits
      wram_exec * [finalSumBody, hlay.baseHRow, hlay.one, hsout, hk_eq, hsmem, hread]
      exact ⟨by wram_simp, by wram_simp [hsmem],
        by wram_simp [Finset.sum_range_succ, Nat.add_assoc]⟩
    · intro _ _ _ ⟨_, hx3_out⟩
      wram_simp at hx3_out
      have hfSub : Fits w (I.src.length +
          ∑ j ∈ Finset.range I.tgt.length, horizDiff I.src I.tgt I.src.length j -
          I.tgt.length) := by
        rw [← editDist_eq_sum_horizDiff I.src I.tgt]
        have := editDist_unit_le_add I.src I.tgt
        fits
      wram_exec * [hlay.rn, hx3_out]
      have hstep : 1 + ((I.src.length - P * t) * (21 * I.tgt.length + 7 + 2) + 2) + 2 +
          (I.tgt.length * (4 + 2) + 2) + 1 ≤
          21 * t * I.tgt.length + 9 * I.src.length + 15 * I.tgt.length + 28 := by
        have hmul : (I.src.length - P * t) * (21 * I.tgt.length + 9) ≤
            t * (21 * I.tgt.length + 9) :=
          Nat.mul_le_mul_right _ hrem_lt.le
        have ht_le : t ≤ I.src.length + I.tgt.length + 2 :=
          blockSize_le_add I.sigma I.src.length I.tgt.length
        nlinarith
      refine ⟨?_, ?_⟩
      · wram_simp
        linarith [hstep]
      · wram_simp
        exact (editDist_eq_sum_horizDiff I.src I.tgt).symm

end Cslib.Algorithms.WordRAM.EditDistance
