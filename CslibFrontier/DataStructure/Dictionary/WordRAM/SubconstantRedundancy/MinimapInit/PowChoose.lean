/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.Layout
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Realize

/-!
# Shared `Minimap` Power and Pascal Table Initialization on the Word RAM

Compiles and verifies the first two initialization stages over `MinimapInitEnv`:
1. **`initPowKProg` (`powK`)**: fills `[mmTabBitOff, mmSubTabOff)` with `spillRadix ^ r` for
   `0 ≤ r ≤ nLeaf`.
2. **`initChooseProg` (`chooseTab`)**: fills the persistent `(uLeaf + 1) * (nLeaf + 1)` Pascal table
   at `chooseOff` with `m.choose j` via dynamic programming (`ChooseTabRep`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initPowKCost`: worst-case memory
  cost bound `4 * (nLeaf + 1)` for `initPowKProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InitPowKPre`: precondition for
  `initPowKProg` at word width `w`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initPowKProg`: parameter-free
  Word-RAM program initializing the `powK` table.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initChooseCost`: worst-case memory
  cost bound `8 * ((uLeaf + 1) * (nLeaf + 1))` for `initChooseProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InitChoosePre`: precondition for
  `initChooseProg` at word width `w`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initChooseProg`: parameter-free
  Word-RAM program initializing `chooseTab`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_initPowK`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initPowKProg_framedTriple`:
  uniform `Realizes .exact` and `Memory.FramedTriple` certificates for `initPowKProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_initChoose`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initChooseProg_framedTriple`:
  uniform `Realizes .exact` and `Memory.FramedTriple` certificates establishing `ChooseTabRep`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace

/-- Worst-case deterministic memory cost upper bound for `initPowKProg`. -/
@[expose] def initPowKCost (nLeaf : ℕ) : ℕ :=
  4 * (nLeaf + 1)

/-- Worst-case deterministic memory cost upper bound for `initChooseProg`. -/
@[expose] def initChooseCost (uLeaf nLeaf : ℕ) : ℕ :=
  8 * ((uLeaf + 1) * (nLeaf + 1))

private def initPowKStepProg : MinimapInitEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, (r, curPow)) => do
    writeBitsAtGenProg
      (⟨env.mm.streamBase, env.mm.mmTabBitOff + r * env.mm.hdrBits, env.mm.hdrBits, env.mm.w⟩,
        curPow)
    if r < env.mm.nLeaf then pure (r + 1, curPow * env.mm.spillRadix) else pure (r + 1, curPow)

private def InitPowKStepPre (w : ℕ) : MinimapInitEnv × (ℕ × ℕ) → Memory.State → Prop
  | (env, (r, curPow)), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
      r ≤ env.mm.nLeaf ∧ curPow ≤ env.mm.spillRadix ^ r

private theorem realizes_initPowKStep :
    Realizes .exact initPowKStepProg WordEncoding.encode WordEncoding.encode
      InitPowKStepPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, r, curPow⟩
    obtain ⟨X, hew, hv, hwf, hr, hcp⟩ := h
    subst hew
    have hbd1 :
        env.mm.mmTabBitOff + r * env.mm.hdrBits + env.mm.hdrBits ≤ mmLookupEndOff env.mm := by
      have h1 := add_mul_le_mul_choose (width := env.mm.hdrBits) (by omega : r < env.mm.nLeaf + 1)
      dsimp only [mmLookupEndOff, mmSubTabOff]
      omega
    have hbd2 : mmLookupEndOff env.mm ≤ mmTablesEndOff env.mm env.rep := by
      dsimp only [mmTablesEndOff, mmRelocOff, mmTransMetaOff]
      omega
    have hpos := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hv.hdrBits_pos)
      (hbd1.trans (hbd2.trans hv.tables_bd))
    have hlt_r := (hcp.trans_lt (hv.spillRadix_pow_lt_hdrBits hr)).trans_le
      (Nat.pow_le_pow_right two_pos hv.hdrBits_le_w)
    have hr_lt : r + 1 ≤ env.mm.nLeaf + 1 := by omega
    have hnr : r + 1 ≤ env.writeEndBit :=
      calc
        r + 1 ≤ (r + 1) * env.mm.hdrBits := Nat.le_mul_of_pos_right _ hv.hdrBits_pos
        _ ≤ (env.mm.nLeaf + 1) * env.mm.hdrBits := Nat.mul_le_mul_right _ hr_lt
        _ ≤ mmSubTabOff env.mm := Nat.le_add_left _ _
        _ ≤ mmLookupEndOff env.mm := Nat.le_add_right _ _
        _ ≤ mmTablesEndOff env.mm env.rep := hbd2
        _ ≤ env.writeEndBit := hv.tables_bd
    have hwf_bd := hv.endBit_fits
    have hwe_le : env.writeEndBit ≤ env.endBit := le_max_right _ _
    dsimp only [BitAccessPre, Fits] at *
    first
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.hdrBits_le_w, hpos, hv.frontier_writeEnd⟩
      | (have hsp : r < env.mm.nLeaf → curPow * env.mm.spillRadix < 2 ^ env.mm.w := fun hrl => by
           have hm := Nat.mul_le_mul_right env.mm.spillRadix hcp
           rw [← Nat.pow_succ] at hm
           exact (hm.trans_lt (hv.spillRadix_pow_lt_hdrBits hrl)).trans_le
             (Nat.pow_le_pow_right two_pos hv.hdrBits_le_w)
         omega)

private def initPowKLoopProg : (MinimapInitEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((env, st₀), fuel) => iterate initPowKStepProg env fuel st₀

private theorem realizes_initPowKLoop :
    Realizes .exact initPowKLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((env, st₀), fuel) s =>
        iterationSafe initPowKStepProg InitPowKStepPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_initPowKStep
    fun ⟨_, _⟩ s => by
    dsimp only [initPowKStepProg]
    rw [memoryCost_bind', memoryCost_writeBitsAtGenProg]
    split_ifs <;> simp

private theorem initPowK_step_mem {X k : ℕ} {env : MinimapInitEnv} {s₀ t : Memory.State}
    (hv : env.Valid X s₀.frontier) (hvt : env.Valid X t.frontier)
    (hwft : Memory.WellFormed env.mm.w t) (hfrt : t.frontier = s₀.frontier)
    (hk : k < env.mm.nLeaf + 1)
    (hbd2 : mmSubTabOff env.mm ≤ mmTablesEndOff env.mm env.rep)
    (hpowt : ∀ r < k, readBitsAt env.mm.streamBase (env.mm.mmTabBitOff + r * env.mm.hdrBits)
      env.mm.hdrBits env.mm.w t.mem = env.mm.spillRadix ^ r)
    (hdisjt : ∀ off width, (off + width ≤ env.mm.mmTabBitOff ∨ mmSubTabOff env.mm ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s₀.mem) :
    let v := env.mm.spillRadix ^ min k env.mm.nLeaf
    let m' := writeBitsAt env.mm.streamBase (env.mm.mmTabBitOff + k * env.mm.hdrBits)
      env.mm.hdrBits env.mm.w t.mem v
    Memory.WellFormed env.mm.w { mem := m', frontier := t.frontier } ∧ t.frontier = s₀.frontier ∧
    (∀ r < k + 1, readBitsAt env.mm.streamBase (env.mm.mmTabBitOff + r * env.mm.hdrBits)
      env.mm.hdrBits env.mm.w m' = env.mm.spillRadix ^ r) ∧
    (∀ off width, (off + width ≤ env.mm.mmTabBitOff ∨ mmSubTabOff env.mm ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w m' =
        readBitsAt env.mm.streamBase off width env.mm.w s₀.mem) := by
  have hk_le : k ≤ env.mm.nLeaf := by omega
  have hmin : min k env.mm.nLeaf = k := Nat.min_eq_left hk_le
  have hbd1 := add_mul_le_mul_choose (width := env.mm.hdrBits) hk
  have hr_step := writeBitsAt_region_step hvt hwft hv.hdrBits_le_w (Nat.le_add_right _ _)
    (by
      dsimp only [mmSubTabOff]
      omega) (hbd2.trans hv.tables_bd) hv.hdrBits_pos
    (bitPos := env.mm.mmTabBitOff + k * env.mm.hdrBits)
    (width := env.mm.hdrBits) (val := env.mm.spillRadix ^ min k env.mm.nLeaf)
  refine ⟨hr_step.1, hfrt, fun r hr => ?_, fun off wid hd =>
    (hr_step.2.2.2.2 off wid hd).trans (hdisjt off wid hd)⟩
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrlt
  · have hlt := hv.spillRadix_pow_lt_hdrBits hk_le
    rw [← hmin] at hlt
    exact (hr_step.2.2.1 hlt).trans (by rw [hmin])
  · have hdisj := add_mul_le_mul_choose (width := env.mm.hdrBits) hrlt
    exact (hr_step.2.2.2.1 _ _ (by omega)).trans (hpowt r hrlt)

private theorem initPowKLoopProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s) :
    iterationSafe initPowKStepProg InitPowKStepPre env.mm.w env (env.mm.nLeaf + 1) (0, 1) s ∧
    Memory.FramedTriple env.mm.w s (initPowKLoopProg ((env, 0, 1), env.mm.nLeaf + 1))
      (4 * (env.mm.nLeaf + 1)) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ r ≤ env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.mm.mmTabBitOff + r * env.mm.hdrBits) env.mm.hdrBits
          env.mm.w s'.mem = env.mm.spillRadix ^ r) ∧
      (∀ off width, (off + width ≤ env.mm.mmTabBitOff ∨ mmSubTabOff env.mm ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  have hbd2 : mmSubTabOff env.mm ≤ mmTablesEndOff env.mm env.rep := by
    dsimp only [mmTablesEndOff, mmRelocOff, mmTransMetaOff, mmLookupEndOff]
    omega
  dsimp only [initPowKLoopProg]
  exact Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := initPowKStepProg)
    (safe := InitPowKStepPre) (d := env) (n := env.mm.nLeaf + 1) (a₀ := (0, 1))
    (c := 4) (S := env.writeRegion)
    (fun k st t =>
      st = (k, env.mm.spillRadix ^ min k env.mm.nLeaf) ∧
      Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ r < k, readBitsAt env.mm.streamBase (env.mm.mmTabBitOff + r * env.mm.hdrBits)
        env.mm.hdrBits env.mm.w t.mem = env.mm.spillRadix ^ r) ∧
      (∀ off width, (off + width ≤ env.mm.mmTabBitOff ∨ mmSubTabOff env.mm ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w t.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem))
    ⟨by simp, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk st t ⟨hst, hwft, hfrt, hpowt, hdisjt⟩ _ => by
      subst hst
      have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
      have hmin : min k env.mm.nLeaf = k := Nat.min_eq_left (by omega)
      have hpos : env.mm.mmTabBitOff + k * env.mm.hdrBits < env.writeEndBit := by
        have hlt_sub : env.mm.mmTabBitOff + k * env.mm.hdrBits < mmSubTabOff env.mm := by
          dsimp only [mmSubTabOff]
          have := hv.hdrBits_pos
          have := Nat.mul_le_mul_right env.mm.hdrBits (by omega : k + 1 ≤ env.mm.nLeaf + 1)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        exact hlt_sub.trans_le (hbd2.trans hv.tables_bd)
      have hw := writeBitsAt_init_ft hv_t hwft hv.hdrBits_le_w hpos
        (bitPos := env.mm.mmTabBitOff + k * env.mm.hdrBits)
        (width := env.mm.hdrBits) (val := env.mm.spillRadix ^ min k env.mm.nLeaf)
      have hmem := initPowK_step_mem hv hv_t hwft hfrt hk hbd2 hpowt hdisjt
      refine ⟨⟨X, rfl, hv_t, hwft, by omega, by rw [hmin]⟩, ?_⟩
      unfold initPowKStepProg
      framed_triple [hw]
      · exact ⟨by rw [hmin, Nat.min_eq_left (by omega : k + 1 ≤ env.mm.nLeaf), pow_succ], hmem⟩
      · exact ⟨by
          rw [hmin, show k = env.mm.nLeaf by omega]
          simp, hmem⟩)
    (fun _ t ⟨_, hwft, hfrt, hpowt, hdisjt⟩ _ =>
      ⟨hwft, hfrt, fun r hr => hpowt r (by omega), hdisjt⟩)

/-- Parameter-free Word-RAM program populating `powK[r] = spillRadix ^ r` for `0 ≤ r ≤ nLeaf`. -/
def initPowKProg (env : MinimapInitEnv) : Memory.Prog Unit := do
  let _ ← initPowKLoopProg ((env, 0, 1), env.mm.nLeaf + 1)
  pure ()

/-- Precondition for `initPowKProg` at word width `w`. -/
@[expose] def InitPowKPre (w : ℕ) (env : MinimapInitEnv) (s : Memory.State) : Prop :=
  ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s

/-- Uniform parameter-free `Realizes .exact` certificate for `initPowKProg`. -/
theorem realizes_initPowK :
    Realizes .exact initPowKProg WordEncoding.encode WordEncoding.encode
      InitPowKPre (fun _ _ => 0) := by
  realize [realizes_initPowKLoop]
  all_goals
    clear hwords
    obtain ⟨X, hew, hv, hwf⟩ := h
    subst hew
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := hv.two_mul_nLeaf_le_uLeaf
    have := hv.nLeaf_pos
    have := hv.six_le_w
    have h64 : 64 ≤ 2 ^ d.mm.w :=
      (by decide : 64 = 2 ^ 6).trans_le (Nat.pow_le_pow_right two_pos hv.six_le_w)
    try dsimp only [Fits]
    first | exact (initPowKLoopProg_framedTriple hv hwf).1 | omega

/-- `Memory.FramedTriple` specification of `initPowKProg`, writing `spillRadix ^ r` to `powK[r]`
for `r ≤ env.mm.nLeaf` within `env.writeRegion` and leaving disjoint intervals outside
`[mmTabBitOff, mmSubTabOff)` unchanged. -/
theorem initPowKProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s) :
    Memory.FramedTriple env.mm.w s (initPowKProg env) (initPowKCost env.mm.nLeaf)
      env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ r ≤ env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.mm.mmTabBitOff + r * env.mm.hdrBits) env.mm.hdrBits
          env.mm.w s'.mem = env.mm.spillRadix ^ r) ∧
      (∀ off width, (off + width ≤ env.mm.mmTabBitOff ∨ mmSubTabOff env.mm ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  have hlp := (initPowKLoopProg_framedTriple hv hwf).2
  unfold initPowKProg initPowKCost
  exact Memory.FramedTriple.call (c₂ := 0) hlp Set.Subset.rfl
    fun _ _ h _ => Memory.FramedTriple.pure h

private def chooseValProg : MinimapInitEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (env, (m, j)) =>
    if j = 0 then pure 1
    else if m = 0 then pure 0
    else do
      let p1 ← readBitsAtGenProg
        ⟨env.mm.streamBase, env.chooseOff + ((m - 1) * (env.mm.nLeaf + 1) + j) * env.rep.subBits,
          env.rep.subBits, env.mm.w⟩
      let p2 ← readBitsAtGenProg
        ⟨env.mm.streamBase,
          env.chooseOff + ((m - 1) * (env.mm.nLeaf + 1) + (j - 1)) * env.rep.subBits,
          env.rep.subBits, env.mm.w⟩
      pure (p1 + p2)

private def ChooseValPre (w : ℕ) : MinimapInitEnv × (ℕ × ℕ) → Memory.State → Prop
  | (env, (m, j)), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ m ≤ env.mm.uLeaf ∧ j ≤ env.mm.nLeaf ∧
      (0 < m → 0 < j →
        readBitsAt env.mm.streamBase
          (env.chooseOff + ((m - 1) * (env.mm.nLeaf + 1) + j) * env.rep.subBits)
          env.rep.subBits w s.mem +
        readBitsAt env.mm.streamBase
          (env.chooseOff + ((m - 1) * (env.mm.nLeaf + 1) + (j - 1)) * env.rep.subBits)
          env.rep.subBits w s.mem < 2 ^ w)

private theorem chooseIdx_lt {u n m j : ℕ} (hm : m ≤ u) (hj : j ≤ n) :
    m * (n + 1) + j < (u + 1) * (n + 1) := by
  have h := Nat.mul_le_mul_right (n + 1) (Nat.add_le_add_right hm 1)
  rw [Nat.succ_mul] at h
  omega

private theorem choosePos_lt_chooseEndBit {env : MinimapInitEnv} {X fr m j : ℕ}
    (hv : env.Valid X fr) (hm : m ≤ env.mm.uLeaf) (hj : j ≤ env.mm.nLeaf) :
    env.chooseOff + (m * (env.mm.nLeaf + 1) + j) * env.rep.subBits < env.chooseEndBit := by
  have := hv.subBits_pos
  have := add_mul_le_mul_choose (width := env.rep.subBits) (chooseIdx_lt hm hj)
  dsimp only [MinimapInitEnv.chooseEndBit]
  omega

private theorem realizes_chooseVal :
    Realizes .exact chooseValProg WordEncoding.encode WordEncoding.encode
      ChooseValPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, m, j⟩
    obtain ⟨X, hew, hv, hm, hj, hadd⟩ := h
    subst hew
    have hm1 : m - 1 ≤ env.mm.uLeaf := by omega
    have hj1 : j - 1 ≤ env.mm.nLeaf := by omega
    have hpos1 := choosePos_lt_chooseEndBit hv hm1 hj
    have hpos2 := choosePos_lt_chooseEndBit hv hm1 hj1
    have hw_lt : 1 < 2 ^ env.mm.w := (by decide : 1 < 2 ^ 1).trans_le
      (Nat.pow_le_pow_right two_pos hv.w_pos)
    have h0_lt : 0 < 2 ^ env.mm.w := Nat.pow_pos two_pos
    have := hv.subBits_pos
    have := hv.subBits_le_w
    have := Nat.lt_two_pow_self (n := env.mm.w)
    have := hv.endBit_fits
    have := hv.choose_bd
    have := hv.writeEnd_le_endBit
    have := hv.uLeaf_lt_pow
    have := hv.nLeaf_lt_pow
    have := hv.two_mul_nLeaf_le_uLeaf
    have := hv.six_le_w
    have := hv.nLeaf_pos
    have := Nat.le_mul_of_pos_right ((m - 1) * (env.mm.nLeaf + 1) + j) hv.subBits_pos
    have := Nat.le_mul_of_pos_right ((m - 1) * (env.mm.nLeaf + 1) + (j - 1)) hv.subBits_pos
    repeat rw [clientState_readBitsAtGenProg] at *
    simp only [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits] at *
    first
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.subBits_le_w,
          hpos1.trans_le hv.choose_bd, hv.frontier_writeEnd⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.subBits_le_w,
          hpos2.trans_le hv.choose_bd, hv.frontier_writeEnd⟩
      | (have := hadd (by omega) (by omega)
         omega)
      | omega

private theorem clientState_chooseValProg {env : MinimapInitEnv} {m j : ℕ} {s : Memory.State} :
    (Memory.spec 0).clientState s (chooseValProg (env, (m, j))) = s := by
  dsimp only [chooseValProg]
  split_ifs
  · rfl
  · rfl
  · rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
      StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
    rfl

private theorem chooseValProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    {m j : ℕ} (hv : env.Valid X s.frontier) (hm : m ≤ env.mm.uLeaf) (hj : j ≤ env.mm.nLeaf)
    (hprev : 0 < m → 0 < j →
      readBitsAt env.mm.streamBase
        (env.chooseOff + ((m - 1) * (env.mm.nLeaf + 1) + j) * env.rep.subBits)
        env.rep.subBits env.mm.w s.mem = (m - 1).choose j ∧
      readBitsAt env.mm.streamBase
        (env.chooseOff + ((m - 1) * (env.mm.nLeaf + 1) + (j - 1)) * env.rep.subBits)
        env.rep.subBits env.mm.w s.mem = (m - 1).choose (j - 1)) :
    Memory.FramedTriple env.mm.w s (chooseValProg (env, (m, j))) 4 ∅ fun v t =>
      v = m.choose j ∧ t = s := by
  dsimp only [chooseValProg]
  have := hv.subBits_pos
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte]
    exact (Memory.FramedTriple.pure (w := env.mm.w) (s := s) (S := ∅)
      ⟨by simp, rfl⟩).mono (Nat.zero_le 4) fun _ _ => id
  · simp only [hj0, ↓reduceIte]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte]
      exact (Memory.FramedTriple.pure (w := env.mm.w) (s := s) (S := ∅)
        ⟨(Nat.choose_eq_zero_of_lt (by omega)).symm, rfl⟩).mono (Nat.zero_le 4) fun _ _ => id
    · simp only [hm0, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hprev (by omega) (by omega)
      have hp1 := choosePos_lt_chooseEndBit hv (by omega : m - 1 ≤ env.mm.uLeaf) hj
      have hp2 := choosePos_lt_chooseEndBit hv (by omega : m - 1 ≤ env.mm.uLeaf)
        (by omega : j - 1 ≤ env.mm.nLeaf)
      have hr1 := readBitsAtGenProg_framedTriple rfl hv.w_pos (hp1.trans_le hv.choose_bd)
        hv.frontier_writeEnd (a := ⟨env.mm.streamBase,
          env.chooseOff + ((m - 1) * (env.mm.nLeaf + 1) + j) * env.rep.subBits,
          env.rep.subBits, env.mm.w⟩)
      have hr2 := readBitsAtGenProg_framedTriple rfl hv.w_pos (hp2.trans_le hv.choose_bd)
        hv.frontier_writeEnd (a := ⟨env.mm.streamBase,
          env.chooseOff + ((m - 1) * (env.mm.nLeaf + 1) + (j - 1)) * env.rep.subBits,
          env.rep.subBits, env.mm.w⟩)
      framed_triple [hr1, hr2]
      refine ⟨?_, rfl⟩
      rw [h1, h2, Nat.add_comm]
      have hm' : (m - 1) + 1 = m := by omega
      have hj' : (j - 1) + 1 = j := by omega
      rw [← hm', ← hj']
      exact (Nat.choose_succ_succ (m - 1) (j - 1)).symm

private def initChooseStepProg : MinimapInitEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, (m, j)) => do
    let val ← chooseValProg (env, (m, j))
    writeBitsAtGenProg
      (⟨env.mm.streamBase, env.chooseOff + (m * (env.mm.nLeaf + 1) + j) * env.rep.subBits,
        env.rep.subBits, env.mm.w⟩, val)
    if j < env.mm.nLeaf then pure (m, j + 1) else pure (m + 1, 0)

private abbrev InitChooseStepPre := ChooseValPre

private theorem realizes_initChooseStep :
    Realizes .exact initChooseStepProg WordEncoding.encode WordEncoding.encode
      InitChooseStepPre (fun _ _ => 0) := by
  realize [realizes_chooseVal, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, m, j⟩
    obtain ⟨X, hew, hv, hm, hj, hadd⟩ := h
    subst hew
    have := hv.subBits_pos
    have hpos : env.chooseOff + (m * (env.mm.nLeaf + 1) + j) * env.rep.subBits <
        env.chooseEndBit := by
      have := add_mul_le_mul_choose (width := env.rep.subBits) (chooseIdx_lt hm hj)
      dsimp only [MinimapInitEnv.chooseEndBit]
      omega
    have hbd_u : m + 1 ≤ env.chooseEndBit := by
      have h1 : m + 1 ≤ (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1) * env.rep.subBits :=
        (Nat.le_mul_of_pos_right (m + 1) (Nat.succ_pos _)).trans
          ((Nat.mul_le_mul_right _ (by omega : m + 1 ≤ env.mm.uLeaf + 1)).trans
            (Nat.le_mul_of_pos_right _ hv.subBits_pos))
      dsimp only [MinimapInitEnv.chooseEndBit]
      omega
    have hbd_j : j + 1 ≤ env.chooseEndBit := by
      have h1 : j + 1 ≤ (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1) * env.rep.subBits :=
        ((by omega : j + 1 ≤ env.mm.nLeaf + 1).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans
          (Nat.le_mul_of_pos_right _ hv.subBits_pos)
      dsimp only [MinimapInitEnv.chooseEndBit]
      omega
    have hwe : env.writeEndBit < 2 ^ env.mm.w :=
      hv.writeEnd_le_endBit.trans_lt hv.endBit_fits
    have := hv.choose_bd
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := hv.nLeaf_pos
    have := hv.two_mul_nLeaf_le_uLeaf
    have := hv.endBit_fits
    have := hv.writeEnd_le_endBit
    have := Nat.le_mul_of_pos_right (m * (env.mm.nLeaf + 1) + j) hv.subBits_pos
    try rw [clientState_chooseValProg] at *
    dsimp only [BitAccessPre, Fits] at *
    first
      | exact ⟨X, rfl, hv, hm, hj, hadd⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.subBits_le_w,
          hpos.trans_le hv.choose_bd, hv.frontier_writeEnd⟩
      | omega

private def initChooseLoopProg : (MinimapInitEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((env, st₀), fuel) => iterate initChooseStepProg env fuel st₀

private theorem realizes_initChooseLoop :
    Realizes .exact initChooseLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((env, st₀), fuel) s =>
        iterationSafe initChooseStepProg InitChooseStepPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode
      realizes_initChooseStep fun _ s => by
    dsimp only [initChooseStepProg]
    rw [memoryCost_bind', memoryCost_bind', memoryCost_writeBitsAtGenProg]
    omega

private theorem div_mod_step {d k : ℕ} (hd : 0 < d) :
    (k + 1) / d = (if k % d + 1 < d then k / d else k / d + 1) ∧
    (k + 1) % d = (if k % d + 1 < d then k % d + 1 else 0) := by
  have hdm : k / d * d + k % d = k := Nat.div_add_mod' k d
  by_cases hlt : k % d + 1 < d
  · simp only [hlt, ↓reduceIte]
    have h1 : k + 1 = k % d + 1 + d * (k / d) := by
      rw [Nat.mul_comm d]
      omega
    exact ⟨by rw [h1, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hlt, Nat.zero_add],
      by rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]⟩
  · have hmod : k % d + 1 = d := by
      have := Nat.mod_lt k hd
      omega
    simp only [hlt, ↓reduceIte]
    have h1 : k + 1 = d * (k / d + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d]
      omega
    exact ⟨by rw [h1, Nat.mul_div_right _ hd], by rw [h1, Nat.mul_mod_right]⟩

private theorem div_mod_encode {a b d : ℕ} (hb : b < d) :
    (a * d + b) / d = a ∧ (a * d + b) % d = b :=
  ⟨Nat.mul_add_div_of_lt a hb,
    (Nat.mul_comm a d ▸ Nat.mul_add_mod d a b).trans (Nat.mod_eq_of_lt hb)⟩

private theorem initChooseStep_prev {X D : ℕ} {env : MinimapInitEnv} {t : Memory.State}
    (_hv : env.Valid X t.frontier) (hD : D = env.mm.nLeaf + 1) {k : ℕ}
    (hcht : ∀ idx < k, readBitsAt env.mm.streamBase (env.chooseOff + idx * env.rep.subBits)
      env.rep.subBits env.mm.w t.mem = (idx / D).choose (idx % D)) :
    0 < k / D → 0 < k % D →
      readBitsAt env.mm.streamBase
        (env.chooseOff + ((k / D - 1) * (env.mm.nLeaf + 1) + k % D) * env.rep.subBits)
        env.rep.subBits env.mm.w t.mem = (k / D - 1).choose (k % D) ∧
      readBitsAt env.mm.streamBase
        (env.chooseOff + ((k / D - 1) * (env.mm.nLeaf + 1) + (k % D - 1)) * env.rep.subBits)
        env.rep.subBits env.mm.w t.mem = (k / D - 1).choose (k % D - 1) := by
  subst hD
  intro hm0 hj0
  have hDp : 0 < env.mm.nLeaf + 1 := Nat.succ_pos _
  have hsub1 : (k / (env.mm.nLeaf + 1) - 1 + 1) * (env.mm.nLeaf + 1) =
      (k / (env.mm.nLeaf + 1) - 1) * (env.mm.nLeaf + 1) + (env.mm.nLeaf + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.sub_add_cancel hm0] at hsub1
  have hk_eq : k / (env.mm.nLeaf + 1) * (env.mm.nLeaf + 1) + k % (env.mm.nLeaf + 1) = k :=
    Nat.div_add_mod' k _
  have hi1 : (k / (env.mm.nLeaf + 1) - 1) * (env.mm.nLeaf + 1) + k % (env.mm.nLeaf + 1) < k := by
    omega
  have hi2 : (k / (env.mm.nLeaf + 1) - 1) * (env.mm.nLeaf + 1) + (k % (env.mm.nLeaf + 1) - 1) <
      k := by omega
  have hd1 := div_mod_encode (a := k / (env.mm.nLeaf + 1) - 1) (b := k % (env.mm.nLeaf + 1))
    (Nat.mod_lt k hDp)
  have hd2 := div_mod_encode (a := k / (env.mm.nLeaf + 1) - 1) (b := k % (env.mm.nLeaf + 1) - 1)
    ((Nat.sub_le _ _).trans_lt (Nat.mod_lt k hDp))
  exact ⟨(hcht _ hi1).trans (by rw [hd1.1, hd1.2]), (hcht _ hi2).trans (by rw [hd2.1, hd2.2])⟩

private theorem initChooseStep_pre {X : ℕ} {env : MinimapInitEnv} {t : Memory.State} {k : ℕ}
    (hv : env.Valid X t.frontier) (hk : k < (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1))
    (hcht : ∀ idx < k, readBitsAt env.mm.streamBase (env.chooseOff + idx * env.rep.subBits)
      env.rep.subBits env.mm.w t.mem = (idx / (env.mm.nLeaf + 1)).choose (idx % (env.mm.nLeaf + 1)))
    (hval_lt : (k / (env.mm.nLeaf + 1)).choose (k % (env.mm.nLeaf + 1)) < 2 ^ env.rep.subBits) :
    InitChooseStepPre env.mm.w (env, k / (env.mm.nLeaf + 1), k % (env.mm.nLeaf + 1)) t := by
  have hDp : 0 < env.mm.nLeaf + 1 := Nat.succ_pos _
  have hm : k / (env.mm.nLeaf + 1) ≤ env.mm.uLeaf :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hDp).mpr hk)
  have hj : k % (env.mm.nLeaf + 1) ≤ env.mm.nLeaf := Nat.lt_succ_iff.mp (Nat.mod_lt k hDp)
  have hprev := initChooseStep_prev hv rfl hcht
  refine ⟨X, rfl, hv, hm, hj, fun hm0 hj0 => ?_⟩
  rw [(hprev hm0 hj0).1, (hprev hm0 hj0).2]
  have hc := (Nat.choose_succ_succ (k / (env.mm.nLeaf + 1) - 1)
    (k % (env.mm.nLeaf + 1) - 1)).symm
  have h1 : (k / (env.mm.nLeaf + 1) - 1) + 1 = k / (env.mm.nLeaf + 1) := by omega
  have h2 : (k % (env.mm.nLeaf + 1) - 1) + 1 = k % (env.mm.nLeaf + 1) := by omega
  simp only [Nat.succ_eq_add_one] at hc
  rw [h1, h2, Nat.add_comm] at hc
  rw [hc]
  exact hval_lt.trans_le (Nat.pow_le_pow_right two_pos hv.subBits_le_w)

private theorem initChooseStep_upd {X : ℕ} {env : MinimapInitEnv} {s : Memory.State} {k : ℕ}
    (hv : env.Valid X s.frontier) (hk : k < (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1))
    (hcht : ∀ idx < k, readBitsAt env.mm.streamBase (env.chooseOff + idx * env.rep.subBits)
      env.rep.subBits env.mm.w s.mem = (idx / (env.mm.nLeaf + 1)).choose (idx % (env.mm.nLeaf + 1)))
    (hval_lt : (k / (env.mm.nLeaf + 1)).choose (k % (env.mm.nLeaf + 1)) < 2 ^ env.rep.subBits)
    (idx : ℕ) (hidx : idx < k + 1) :
    readBitsAt env.mm.streamBase (env.chooseOff + idx * env.rep.subBits) env.rep.subBits env.mm.w
      (writeBitsAt env.mm.streamBase (env.chooseOff + k * env.rep.subBits) env.rep.subBits
        env.mm.w s.mem ((k / (env.mm.nLeaf + 1)).choose (k % (env.mm.nLeaf + 1)))) =
      (idx / (env.mm.nLeaf + 1)).choose (idx % (env.mm.nLeaf + 1)) := by
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hidx) with rfl | hidx_lt
  · exact readBitsAt_writeBitsAt_self _ _ _ _ _ hval_lt
  · have hdisj := add_mul_le_mul_choose (width := env.rep.subBits) hidx_lt
    exact (readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by omega) s.mem _).trans
      (hcht idx hidx_lt)

private theorem initChooseStepProg_ft {X D : ℕ} {env : MinimapInitEnv} {s₀ t : Memory.State}
    (hv : env.Valid X s₀.frontier) (hD : D = env.mm.nLeaf + 1) {k : ℕ}
    (hk : k < (env.mm.uLeaf + 1) * D)
    (hwft : Memory.WellFormed env.mm.w t) (hfrt : t.frontier = s₀.frontier)
    (hcht : ∀ idx < k, readBitsAt env.mm.streamBase (env.chooseOff + idx * env.rep.subBits)
      env.rep.subBits env.mm.w t.mem = (idx / D).choose (idx % D))
    (hdisjt : ∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s₀.mem) :
    InitChooseStepPre env.mm.w (env, k / D, k % D) t ∧
    Memory.FramedTriple env.mm.w t (initChooseStepProg (env, k / D, k % D)) 8 env.writeRegion
      fun st' t' =>
      st' = ((k + 1) / D, (k + 1) % D) ∧ Memory.WellFormed env.mm.w t' ∧
      t'.frontier = s₀.frontier ∧
      (∀ idx < k + 1, readBitsAt env.mm.streamBase (env.chooseOff + idx * env.rep.subBits)
        env.rep.subBits env.mm.w t'.mem = (idx / D).choose (idx % D)) ∧
      (∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w t'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s₀.mem) := by
  subst hD
  have hDp : 0 < env.mm.nLeaf + 1 := Nat.succ_pos _
  have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
  have := hv.subBits_pos
  have hm : k / (env.mm.nLeaf + 1) ≤ env.mm.uLeaf :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hDp).mpr hk)
  have hj : k % (env.mm.nLeaf + 1) ≤ env.mm.nLeaf := Nat.lt_succ_iff.mp (Nat.mod_lt k hDp)
  have hk_eq : k / (env.mm.nLeaf + 1) * (env.mm.nLeaf + 1) + k % (env.mm.nLeaf + 1) = k :=
    Nat.div_add_mod' k _
  have hcv := chooseValProg_framedTriple hv_t hm hj (initChooseStep_prev hv_t rfl hcht)
  have hbd1 := add_mul_le_mul_choose (width := env.rep.subBits) hk
  have hcho := hv.choose_bd
  dsimp only [MinimapInitEnv.chooseEndBit] at hcho
  rw [Nat.add_mul, Nat.one_mul] at hbd1 hcho
  have hpos_le : env.chooseOff + k * env.rep.subBits + env.rep.subBits ≤ env.chooseEndBit := by
    dsimp only [MinimapInitEnv.chooseEndBit]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hr_step := writeBitsAt_region_step hv_t hwft hv.subBits_le_w (Nat.le_add_right _ _)
    hpos_le hv.choose_bd hv.subBits_pos (lo := env.chooseOff) (hi := env.chooseEndBit)
    (bitPos := env.chooseOff + k * env.rep.subBits) (width := env.rep.subBits)
    (val := (k / (env.mm.nLeaf + 1)).choose (k % (env.mm.nLeaf + 1)))
  have hw := writeBitsAt_init_ft hv_t hwft hv.subBits_le_w (by omega :
      env.chooseOff + k * env.rep.subBits < env.writeEndBit)
    (width := env.rep.subBits) (bitPos := env.chooseOff + k * env.rep.subBits)
    (val := (k / (env.mm.nLeaf + 1)).choose (k % (env.mm.nLeaf + 1)))
  have hval_lt : (k / (env.mm.nLeaf + 1)).choose (k % (env.mm.nLeaf + 1)) < 2 ^ env.rep.subBits :=
    ((choose_le_choose_of_two_mul_le hv.two_mul_nLeaf_le_uLeaf hm hj).trans_eq
      hv.chooseUn_eq.symm).trans_lt hv.chooseUn_lt_pow
  refine ⟨initChooseStep_pre hv_t hk hcht hval_lt, ?_⟩
  unfold initChooseStepProg
  simp only [hk_eq]
  obtain ⟨hd1, hd2⟩ := div_mod_step hDp (k := k)
  by_cases hlt : k % (env.mm.nLeaf + 1) < env.mm.nLeaf <;> simp only [hlt, ↓reduceIte] <;>
    framed_triple [hcv, hw] <;> exact ⟨Prod.ext (hd1.trans (by split_ifs <;> omega)).symm
      (hd2.trans (by split_ifs <;> omega)).symm, hr_step.1, hfrt, initChooseStep_upd hv_t hk hcht
      hval_lt, fun off wid h => (hr_step.2.2.2.2 off wid h).trans (hdisjt off wid h)⟩

private theorem initChooseLoopProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s) :
    iterationSafe initChooseStepProg InitChooseStepPre env.mm.w env
      ((env.mm.uLeaf + 1) * (env.mm.nLeaf + 1)) (0, 0) s ∧
    Memory.FramedTriple env.mm.w s
      (initChooseLoopProg ((env, 0, 0), (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1)))
      (8 * ((env.mm.uLeaf + 1) * (env.mm.nLeaf + 1))) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      ChooseTabRep env.mm env.rep env.chooseOff s'.mem ∧
      (∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  set D := env.mm.nLeaf + 1
  have hD : 0 < D := Nat.succ_pos _
  dsimp only [initChooseLoopProg]
  exact Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := initChooseStepProg)
    (safe := InitChooseStepPre) (d := env) (n := (env.mm.uLeaf + 1) * D) (a₀ := (0, 0)) (c := 8)
    (S := env.writeRegion)
    (fun k st t =>
      st = (k / D, k % D) ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ idx < k, readBitsAt env.mm.streamBase (env.chooseOff + idx * env.rep.subBits)
        env.rep.subBits env.mm.w t.mem = (idx / D).choose (idx % D)) ∧
      (∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w t.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem))
    ⟨by simp, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk st t ⟨hst, hwft, hfrt, hcht, hdisjt⟩ _ => by
      subst hst
      exact initChooseStepProg_ft hv rfl hk hwft hfrt hcht hdisjt)
    (fun _ t ⟨_, hwft, hfrt, hcht, hdisjt⟩ _ =>
      ⟨hwft, hfrt, ⟨fun m hm j hj => by
        have h1 := hcht (m * D + j) (chooseIdx_lt hm hj)
        have hdm := div_mod_encode (a := m) (Nat.lt_succ_of_le hj : j < D)
        rwa [hdm.1, hdm.2] at h1⟩, hdisjt⟩)

/-- Parameter-free Word-RAM program populating `chooseTab` at `env.chooseOff`. -/
def initChooseProg (env : MinimapInitEnv) : Memory.Prog Unit := do
  let _ ← initChooseLoopProg ((env, 0, 0), (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1))
  pure ()

/-- Precondition for `initChooseProg` at word width `w`. -/
abbrev InitChoosePre := InitPowKPre

/-- Uniform parameter-free `Realizes .exact` certificate for `initChooseProg`. -/
theorem realizes_initChoose :
    Realizes .exact initChooseProg WordEncoding.encode WordEncoding.encode
      InitChoosePre (fun _ _ => 0) := by
  realize [realizes_initChooseLoop]
  all_goals
    clear hwords
    obtain ⟨X, hew, hv, hwf⟩ := h
    subst hew
    have hmul : (d.mm.uLeaf + 1) * (d.mm.nLeaf + 1) < 2 ^ d.mm.w := by
      have := hv.subBits_pos
      have h1 : (d.mm.uLeaf + 1) * (d.mm.nLeaf + 1) ≤
          (d.mm.uLeaf + 1) * (d.mm.nLeaf + 1) * d.rep.subBits := Nat.le_mul_of_pos_right _ this
      have := hv.choose_bd
      have := hv.writeEnd_le_endBit
      have := hv.endBit_fits
      dsimp only [MinimapInitEnv.chooseEndBit, Fits] at *
      omega
    have h1u : d.mm.uLeaf + 1 ≤ (d.mm.uLeaf + 1) * (d.mm.nLeaf + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h1n : d.mm.nLeaf + 1 ≤ (d.mm.uLeaf + 1) * (d.mm.nLeaf + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have := hv.uLeaf_lt_pow
    have := hv.nLeaf_lt_pow
    try dsimp only [Fits]
    first | exact (initChooseLoopProg_framedTriple hv hwf).1 | omega

/-- `Memory.FramedTriple` specification of `initChooseProg`, establishing `ChooseTabRep` within
`env.writeRegion` and leaving disjoint intervals outside `[chooseOff, chooseEndBit)` unchanged. -/
theorem initChooseProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s) :
    Memory.FramedTriple env.mm.w s (initChooseProg env)
      (initChooseCost env.mm.uLeaf env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      ChooseTabRep env.mm env.rep env.chooseOff s'.mem ∧
      (∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  have hlp := (initChooseLoopProg_framedTriple hv hwf).2
  unfold initChooseProg initChooseCost
  exact Memory.FramedTriple.call (c₂ := 0) hlp Set.Subset.rfl
    fun _ _ h _ => Memory.FramedTriple.pure h

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
