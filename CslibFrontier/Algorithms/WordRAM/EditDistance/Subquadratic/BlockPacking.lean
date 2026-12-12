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
# Phases 3–5 Verification: Block Packing (`U`, `V`) and `H` Initialization

Verifies the three linear-time preprocessing phases after table construction:

* `exec_packUCode`: packs `P = ⌊m / t⌋` source blocks into `U`.
* `exec_packVCode`: packs `Q = ⌈n / t⌉` zero-padded target blocks into `V`.
* `exec_initHCode`: initializes all `Q` entries of `H` to `3 ^ t - 1` (all `+1` differences).

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.exec_packUCode`
* `Cslib.Algorithms.WordRAM.EditDistance.exec_packVCode`
* `Cslib.Algorithms.WordRAM.EditDistance.exec_initHCode`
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

private theorem exec_packBlocksCode {σ m n w B N baseAddr : ℕ}
    {limReg baseReg : Fin 38} {innerBody : Code .standard 38}
    (hw : Fits w (workspaceBound σ m n))
    (blockFn : ℕ → ℕ → ℕ)
    {x : Data 38} (hlay : LayoutRegs σ m n x)
    (hlim : x.regs limReg = N) (hlim_ne : limReg ≠ rIdx)
    (hbase : ∀ st, LayoutRegs σ m n st → st.regs baseReg = baseAddr)
    (hpres_out : (packBlockBody baseReg innerBody).Preserves limReg)
    (hpres_in : innerBody.Preserves rT)
    (hfitBase : Fits w (baseAddr + N))
    (hfitNt : Fits w (N * blockSize σ m n))
    (hinner : ∀ (st : Data 38) (idx : ℕ),
      LayoutRegs σ m n st → (∀ a < baseAddr, st.mem a = x.mem a) → idx < N →
      ∀ (st' : Data 38) (k : ℕ),
        LayoutRegs σ m n st' → st'.mem = st.mem → st'.regs rIdx = idx →
        st'.regs rRow = idx * blockSize σ m n → st'.regs rPow = σ ^ k →
        st'.regs rOutCode = packRadix σ k (blockFn idx) →
        st'.regs rCol = k → k < blockSize σ m n →
        ∃ z, ExecWithin w innerBody st' z B ∧
          LayoutRegs σ m n z ∧ z.mem = st.mem ∧ z.regs rIdx = idx ∧
          z.regs rRow = idx * blockSize σ m n ∧ z.regs rPow = σ ^ (k + 1) ∧
          z.regs rOutCode = packRadix σ (k + 1) (blockFn idx) ∧ z.regs rCol = k + 1) :
    ∃ y, ExecWithin w (packBlocksCode limReg baseReg innerBody) x y
        (1 + (N * (blockSize σ m n * (B + 2) + 9 + 2) + 2)) ∧
      LayoutRegs σ m n y ∧
      (∀ a < baseAddr, y.mem a = x.mem a) ∧
      (∀ idx < N, y.mem (baseAddr + idx) = packRadix σ (blockSize σ m n) (blockFn idx)) := by
  let t := blockSize σ m n
  have hws := hw
  dsimp only [workspaceBound] at hws
  let Pinv (idx : ℕ) (st : Data 38) : Prop :=
    LayoutRegs σ m n st ∧
    (∀ a < baseAddr, st.mem a = x.mem a) ∧
    (∀ idx' < idx, st.mem (baseAddr + idx') = packRadix σ t (blockFn idx'))
  dsimp only [packBlockBody] at hpres_out
  refine WP.exists_execWithin ?_
  wram_exec * [packBlocksCode]
  dsimp only [packBlockBody]
  refine WP.loop_count (N := N) (T := t * (B + 2) + 9) Pinv hpres_out
    (by wram_simp [hlim, hlim_ne])
    (by wram_simp [Nat.zero_le])
    ⟨by struct_frame hlay, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro idx hidx _ mem hidx_eq ⟨hslay, hslow, hsblk⟩
    wram_simp at hidx_eq hslow hsblk
    have : idx * t ≤ N * t := Nat.mul_le_mul_right t hidx.le
    let Pin (k : ℕ) (q : Data 38) : Prop :=
      LayoutRegs σ m n q ∧ q.mem = mem ∧ q.regs rIdx = idx ∧ q.regs rRow = idx * t ∧
      q.regs rPow = σ ^ k ∧ q.regs rOutCode = packRadix σ k (blockFn idx)
    wram_exec * [hslay.rt, hidx_eq]
    refine WP.loop_count (N := t) (T := B) Pin hpres_in
      (by wram_simp [hslay.rt, t])
      (by wram_simp [Nat.zero_le])
      ⟨by struct_frame hslay, by wram_simp, by wram_simp [hidx_eq],
        by wram_simp [t],
        by wram_simp [pow_zero], by wram_simp [packRadix, Finset.range_zero, Finset.sum_empty]⟩
      ?_ ?_
    · intro k hk _ _ hk_eq ⟨hqlay, hqmem, hqidx, hqrow, hqpow, hqout⟩
      wram_simp at hk_eq hqmem hqidx hqrow hqpow hqout
      obtain ⟨z, hez, h1, h2, h3, h4, h5, h6, h7⟩ :=
        hinner _ idx hslay (fun a ha => by wram_simp [hslow a ha]) hidx _ k hqlay
          (by wram_simp [hqmem]) hqidx hqrow hqpow hqout hk_eq hk
      exact WP.of_execWithin hez ⟨le_rfl, h7, h1, by wram_simp [h2], h3, h4, h5, h6⟩
    · intro _ _ _ ⟨hl2, hs2_mem, hs2_idx, _, _, hs2_out⟩
      wram_exec * [hbase _ hl2, hl2.one, hs2_idx, hs2_out]
      refine ⟨by wram_simp, by struct_frame hl2,
        fun a ha => by update_simp using (congrFun hs2_mem a).trans (hslow a ha),
        fun idx' hidx' => ?_⟩
      by_cases heq : idx' = idx
      · subst heq
        update_simp
      · update_simp using (congrFun hs2_mem _).trans (hsblk idx' (by omega))
  · intro _ _ _ ⟨hylay, hylow, hyblk⟩
    refine ⟨?_, hylay, hylow, hyblk⟩
    wram_simp
    dsimp only [t]
    omega

/-- Phase 3 execution: `packUCode` packs all `⌊m / t⌋` source blocks into `U`. -/
theorem exec_packUCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    {x : Data 38} (hlay : LayoutRegs I.sigma I.src.length I.tgt.length x)
    (hxmem : ∀ i (hi : i < I.src.length), x.mem (4 + i) = (I.src[i]'hi).val) :
    ∃ y, ExecWithin w packUCode x y (20 * I.src.length + 3) ∧
      LayoutRegs I.sigma I.src.length I.tgt.length y ∧
      (∀ a < baseUAddr I.sigma I.src.length I.tgt.length, y.mem a = x.mem a) ∧
      (∀ p < I.src.length / blockSize I.sigma I.src.length I.tgt.length,
        y.mem (baseUAddr I.sigma I.src.length I.tgt.length + p) = srcBlockCode I p) := by
  have hws := hw
  dsimp only [FinAlphabetInstance.FitsWidth, workspaceBound] at hws
  let t := blockSize I.sigma I.src.length I.tgt.length
  let P := I.src.length / t
  have hfitPS : Fits w (I.sigma ^ t) := fits_pow_sigma hw
  have hfitT : Fits w t := fits_blockSize hw
  have : P * t ≤ I.src.length := Nat.div_mul_le_self I.src.length t
  obtain ⟨y, he, hylay, hylow, hyu⟩ :=
    exec_packBlocksCode (σ := I.sigma) (m := I.src.length) (n := I.tgt.length)
      (limReg := rP) (baseReg := rBaseU) (innerBody := packUInnerBody) (B := 7) (N := P)
      (baseAddr := baseUAddr I.sigma I.src.length I.tgt.length) hw
      (fun p r => if h : p * t + r < I.src.length then (I.src[p * t + r]'h).val else 0) hlay
      hlay.rp (by decide) (fun _ h => h.baseU) (by decide) (by decide)
      (Fits.of_le hw (baseUAddr_add_P_le I.sigma I.src.length I.tgt.length)) (by fits)
      fun st p _ hslow hp q k hqlay hqmem hqidx hqrow hqpow hqout hk_eq hk => by
        change k < t at hk
        change q.regs rRow = p * t at hqrow
        have hpt_le : p * t + t ≤ I.src.length := by stride_omega
        have hlt_m : p * t + k < I.src.length := by omega
        have hread : q.mem (4 + (p * t + k)) =
            if h : p * t + k < I.src.length then (I.src[p * t + k]'h).val else 0 := by
          rw [hqmem, hslow _ (by wram_omega), hxmem (p * t + k) hlt_m, dite_eq_left hlt_m]
        obtain ⟨hfMul, hfAdd, hfPow⟩ := fits_packRadix_step hfitPS
          (fun r => if h : p * t + r < I.src.length then (I.src[p * t + r]'h).val else 0)
          (fun r hr => by
            rw [dite_eq_left (by omega)]
            exact (I.src[p * t + r]'(by omega)).isLt) hk
        wram_exec * [packUInnerBody, radixAccumStep, hqlay.one, hqlay.rsig, hqlay.baseX,
          hqrow, hqpow, hqout, hk_eq, hread]
        exact ⟨by struct_frame hqlay,
          by wram_simp [hqmem], by wram_simp [hqidx], by wram_simp [hqrow, t],
          by wram_simp [pow_succ], by wram_simp [packRadix, Finset.sum_range_succ], by wram_simp⟩
  have hstep : 1 + (P * (t * (7 + 2) + 9 + 2) + 2) ≤ 20 * I.src.length + 3 := by
    have hP : P ≤ I.src.length := Nat.div_le_self I.src.length t
    nlinarith
  exact ⟨y, he.mono hstep, hylay, hylow, hyu⟩

/-- Phase 4 execution: `packVCode` packs all `⌈n / t⌉` padded target blocks into `V`. -/
theorem exec_packVCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    {x : Data 38} (hlay : LayoutRegs I.sigma I.src.length I.tgt.length x)
    (hymem : ∀ j (hj : j < I.tgt.length), x.mem (4 + I.src.length + j) = (I.tgt[j]'hj).val) :
    ∃ y, ExecWithin w packVCode x y (10 * I.src.length + 31 * I.tgt.length + 23) ∧
      LayoutRegs I.sigma I.src.length I.tgt.length y ∧
      (∀ a < baseVAddr I.sigma I.src.length I.tgt.length, y.mem a = x.mem a) ∧
      (∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
        y.mem (baseVAddr I.sigma I.src.length I.tgt.length + q) = tgtBlockCode I q) := by
  have hws := hw
  dsimp only [FinAlphabetInstance.FitsWidth, workspaceBound] at hws
  let t := blockSize I.sigma I.src.length I.tgt.length
  let Q := colBlocks t I.tgt.length
  have hfitPS : Fits w (I.sigma ^ t) := fits_pow_sigma hw
  have hfitT : Fits w t := fits_blockSize hw
  have hfitQt : Fits w (Q * t) := fits_colBlocks_mul hw
  let blockFn (q c : ℕ) : ℕ :=
    if h : q * t + c < I.tgt.length then (I.tgt[q * t + c]'h).val else 0
  obtain ⟨y, he, hylay, hylow, hyv⟩ :=
    exec_packBlocksCode (σ := I.sigma) (m := I.src.length) (n := I.tgt.length)
      (limReg := rQ) (baseReg := rBaseV) (innerBody := packVInnerBody) (B := 8) (N := Q)
      (baseAddr := baseVAddr I.sigma I.src.length I.tgt.length) hw blockFn
      hlay hlay.rq (by decide) (fun _ h => h.baseV) (by decide) (by decide)
      (Fits.of_le hw (baseVAddr_add_Q_le I.sigma I.src.length I.tgt.length)) hfitQt
      fun st q _ hslow hq st' k hqlay hqmem hqidx hqrow hqpow hqout hk_eq hk => by
        change k < t at hk
        change st'.regs rRow = q * t at hqrow
        have hqt_le : q * t + t ≤ Q * t := by stride_omega
        obtain ⟨hfMul, hfAdd, hfPow⟩ := fits_packRadix_step hfitPS (blockFn q)
          (fun c _ => by
            dsimp only [blockFn]
            split_ifs with h
            · exact (I.tgt[q * t + c]'h).isLt
            · exact I.sigma_pos) hk
        by_cases hlt_n : q * t + k < I.tgt.length
        · have hread : st'.mem (4 + I.src.length + (q * t + k)) = blockFn q k := by
            rw [hqmem, hslow _ (by wram_omega [Nat.zero_le (I.src.length / t)]),
              hymem (q * t + k) hlt_n]
            dsimp only [blockFn]
            rw [dite_eq_left hlt_n]
          wram_exec * [packVInnerBody, radixAccumStep, hqlay.one, hqlay.rn, hqlay.rsig,
            hqlay.baseY, hqrow, hqpow, hqout, hk_eq, hlt_n, hread]
          exact ⟨by struct_frame hqlay,
            by wram_simp [hqmem], by wram_simp [hqidx], by wram_simp [hqrow, t],
            by wram_simp [pow_succ], by wram_simp [packRadix, Finset.sum_range_succ], by wram_simp⟩
        · have hfk0 : blockFn q k = 0 := dite_eq_right hlt_n
          rw [hfk0] at hfAdd
          wram_exec * [packVInnerBody, radixAccumStep, hqlay.one, hqlay.rn, hqlay.rsig,
            hqrow, hqpow, hqout, hk_eq, hlt_n]
          refine ⟨by struct_frame hqlay,
            by wram_simp [hqmem], by wram_simp [hqidx], by wram_simp [hqrow, t],
            by wram_simp [pow_succ], ?_, by wram_simp⟩
          wram_simp [packRadix, Finset.sum_range_succ, hfk0]
  have hstep : 1 + (Q * (t * (8 + 2) + 9 + 2) + 2) ≤
      10 * I.src.length + 31 * I.tgt.length + 23 := by
    have h := colBlocks_loop_steps_le (σ := I.sigma) (m := I.src.length) (n := I.tgt.length)
      (a := 10) (b := 11)
    have heq : t * (8 + 2) + 9 + 2 = 10 * t + 11 := by ring
    dsimp only [Q, t] at heq ⊢
    rw [heq]
    exact h
  exact ⟨y, he.mono hstep, hylay, hylow, hyv⟩

/-- Phase 5 execution: `initHCode` initializes all `Q` entries of `H` to `3 ^ t - 1`. -/
theorem exec_initHCode {σ m n w : ℕ}
    (hw : Fits w (workspaceBound σ m n)) {x : Data 38} (hlay : LayoutRegs σ m n x) :
    ∃ y, ExecWithin w initHCode x y (5 * n + 4) ∧
      LayoutRegs σ m n y ∧
      (∀ a < baseHAddr σ m n, y.mem a = x.mem a) ∧
      (∀ q < colBlocks (blockSize σ m n) n,
        y.mem (baseHAddr σ m n + q) = 3 ^ blockSize σ m n - 1) := by
  let t := blockSize σ m n
  let Q := colBlocks t n
  have ht_pos : 1 ≤ t := blockSize_pos σ m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hw
  have := baseHAddr_add_Q_le σ m n
  let Pinv (q : ℕ) (st : Data 38) : Prop :=
    (∀ a < baseHAddr σ m n, st.mem a = x.mem a) ∧
    (∀ q' < q, st.mem (baseHAddr σ m n + q') = 3 ^ t - 1)
  refine WP.exists_execWithin ?_
  wram_exec * [initHCode, hlay.rp3, hlay.one]
  refine WP.loop_count (N := Q) (T := 3) Pinv (by decide)
    (by
      wram_simp [hlay.rq]
      rfl)
    (by
      wram_simp
      exact Nat.zero_le _)
    ⟨fun _ _ => rfl, fun _ hq => absurd hq (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro q hq _ _ hq_eq ⟨hslow, hsh⟩
    wram_simp at hq_eq hslow hsh
    have : q + 1 ≤ colBlocks (blockSize σ m n) n := hq
    wram_exec * [initHBody, hlay.baseH, hlay.one, hq_eq]
    refine ⟨by wram_simp, fun a ha => by update_simp using hslow a ha, fun q' hq' => ?_⟩
    by_cases hqq : q' = q
    · subst hqq
      update_simp
    · update_simp using hsh q' (by omega)
  · intro _ _ _ ⟨hylow, hyh⟩
    have hQ : colBlocks (blockSize σ m n) n ≤ n := colBlocks_le ht_pos
    refine ⟨?_, by struct_frame hlay, hylow, hyh⟩
    wram_simp [Q, t]
    omega

end Cslib.Algorithms.WordRAM.EditDistance
