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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpLayout
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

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
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InitPowKPre`: shared precondition
  for `initPowKProg` and `initChooseProg` at word width `w`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initPowKProg`: parameter-free
  Word-RAM program initializing the `powK` table.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initChooseCost`: worst-case memory
  cost bound `8 * ((uLeaf + 1) * (nLeaf + 1))` for `initChooseProg`.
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
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp (mul_add_lt_mul_bound)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.Tactic

/-- Worst-case deterministic memory cost upper bound for `initPowKProg`. -/
@[expose] def initPowKCost (nLeaf : ℕ) : ℕ :=
  4 * (nLeaf + 1)

/-- Worst-case deterministic memory cost upper bound for `initChooseProg`. -/
@[expose] def initChooseCost (uLeaf nLeaf : ℕ) : ℕ :=
  8 * ((uLeaf + 1) * (nLeaf + 1))

private theorem writeBitsAt_init_ft {env : MinimapInitEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.ctx.env.w s)
    {bitPos width val : ℕ} (hkw : width ≤ env.ctx.env.w) (hpos : bitPos < env.writeEndBit) :
    Memory.FramedTriple env.ctx.env.w s
      (writeBitsAtGenProg (⟨env.ctx.env.streamBase, bitPos, width, env.ctx.env.w⟩, val))
      4 env.writeRegion fun r t =>
      r = () ∧ t =
        { mem := writeBitsAt env.ctx.env.streamBase bitPos width env.ctx.env.w s.mem val
          frontier := s.frontier } :=
  (writeBitsAtGenProg_framedTriple rfl hkw hpos hwf hv.frontier_le).mono le_rfl
    fun _ _ h => ⟨rfl, h⟩

private def initPowKStepProg : MinimapInitEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, (r, curPow)) => do
    writeBitsAtGenProg
      (⟨env.ctx.env.streamBase, env.ctx.env.mmTabBitOff + r * env.ctx.env.hdrBits,
        env.ctx.env.hdrBits, env.ctx.env.w⟩, curPow)
    if r < env.ctx.env.nLeaf then pure (r + 1, curPow * env.ctx.env.spillRadix)
    else pure (r + 1, curPow)

private def InitPowKStepPre (w : ℕ) : MinimapInitEnv × (ℕ × ℕ) → Memory.State → Prop
  | (env, (r, curPow)), s =>
    ∃ X, env.ctx.env.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
      r ≤ env.ctx.env.nLeaf ∧ curPow ≤ env.ctx.env.spillRadix ^ r

private theorem realizes_initPowKStep :
    Realizes .exact initPowKStepProg WordEncoding.encode WordEncoding.encode
      InitPowKStepPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, r, curPow⟩
    obtain ⟨X, hew, hv, hwf, hr, hcp⟩ := h
    subst hew
    have hbd1 : env.ctx.env.mmTabBitOff + r * env.ctx.env.hdrBits + env.ctx.env.hdrBits ≤
        mmLookupEndOff env.ctx.env := by
      have h1 := StrideOmega.mul_add_le_of_lt (s := env.ctx.env.hdrBits)
        (by omega : r < env.ctx.env.nLeaf + 1)
      dsimp only [mmLookupEndOff, mmSubTabOff]
      omega
    have hbd2 : mmLookupEndOff env.ctx.env ≤ mmTablesEndOff env.ctx.env env.ctx.layout := by
      dsimp only [mmTablesEndOff, mmRelocOff, mmTransMetaOff]
      omega
    have htbl := le_max_left (mmTablesEndOff env.ctx.env env.ctx.layout) env.chooseEndBit
    have hpos := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hv.hdrBits_pos)
      (hbd1.trans (hbd2.trans htbl))
    have hlt_r := (hcp.trans_lt (hv.spillRadix_pow_lt_hdrBits hr)).trans_le
      (Nat.pow_le_pow_right two_pos hv.hdrBits_le_w)
    have hnr : r + 1 ≤ env.writeEndBit := by
      have := hv.hdrBits_pos
      dsimp only [MinimapInitEnv.writeEndBit, mmTablesEndOff, mmRelocOff, mmTransMetaOff,
        mmLookupEndOff, mmSubTabOff] at *
      stride_omega
    have hwf_bd := hv.writeEndBit_fits
    dsimp only [BitAccessPre, Fits, MinimapInitEnv.writeEndBit] at *
    first
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.hdrBits_le_w, hpos, hv.frontier_le⟩
      | (have hsp : r < env.ctx.env.nLeaf →
            curPow * env.ctx.env.spillRadix < 2 ^ env.ctx.env.w := fun hrl => by
           have hm := Nat.mul_le_mul_right env.ctx.env.spillRadix hcp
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
    (hvt : env.Valid X t.frontier)
    (hwft : Memory.WellFormed env.ctx.env.w t) (hfrt : t.frontier = s₀.frontier)
    (hk : k < env.ctx.env.nLeaf + 1)
    (hpowt : ∀ r < k,
      readBitsAt env.ctx.env.streamBase (env.ctx.env.mmTabBitOff + r * env.ctx.env.hdrBits)
        env.ctx.env.hdrBits env.ctx.env.w t.mem = env.ctx.env.spillRadix ^ r)
    (hdisjt : ∀ off width, (off + width ≤ env.ctx.env.mmTabBitOff ∨ mmSubTabOff env.ctx.env ≤ off) →
      readBitsAt env.ctx.env.streamBase off width env.ctx.env.w t.mem =
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s₀.mem) :
    let v := env.ctx.env.spillRadix ^ min k env.ctx.env.nLeaf
    let m' := writeBitsAt env.ctx.env.streamBase (env.ctx.env.mmTabBitOff + k * env.ctx.env.hdrBits)
      env.ctx.env.hdrBits env.ctx.env.w t.mem v
    Memory.WellFormed env.ctx.env.w { mem := m', frontier := t.frontier } ∧
    t.frontier = s₀.frontier ∧
    (∀ r < k + 1,
      readBitsAt env.ctx.env.streamBase (env.ctx.env.mmTabBitOff + r * env.ctx.env.hdrBits)
        env.ctx.env.hdrBits env.ctx.env.w m' = env.ctx.env.spillRadix ^ r) ∧
    (∀ off width, (off + width ≤ env.ctx.env.mmTabBitOff ∨ mmSubTabOff env.ctx.env ≤ off) →
      readBitsAt env.ctx.env.streamBase off width env.ctx.env.w m' =
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s₀.mem) := by
  have hk_le : k ≤ env.ctx.env.nLeaf := by omega
  have hmin : min k env.ctx.env.nLeaf = k := Nat.min_eq_left hk_le
  have hbd1 := StrideOmega.mul_add_le_of_lt (s := env.ctx.env.hdrBits) hk
  refine ⟨hwft.writeBitsAt hvt.hdrBits_le_w _, hfrt, fun r hr => ?_, fun off wid hd => ?_⟩
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrlt
    · have hlt := hvt.spillRadix_pow_lt_hdrBits hk_le
      rw [← hmin] at hlt
      exact (readBitsAt_writeBitsAt_self _ _ _ _ _ hlt).trans (by rw [hmin])
    · have hdisj := StrideOmega.mul_add_le_of_lt (s := env.ctx.env.hdrBits) hrlt
      exact (readBitsAt_writeBitsAt_of_disjoint hvt.w_pos (by omega) t.mem _).trans (hpowt r hrlt)
  · have hsub :
        mmSubTabOff env.ctx.env =
          env.ctx.env.mmTabBitOff + (env.ctx.env.nLeaf + 1) * env.ctx.env.hdrBits := rfl
    exact (readBitsAt_writeBitsAt_of_disjoint hvt.w_pos (by omega) t.mem _).trans
      (hdisjt off wid hd)

private theorem initPowKLoopProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.ctx.env.w s) :
    iterationSafe initPowKStepProg InitPowKStepPre env.ctx.env.w env
      (env.ctx.env.nLeaf + 1) (0, 1) s ∧
    Memory.FramedTriple env.ctx.env.w s (initPowKLoopProg ((env, 0, 1), env.ctx.env.nLeaf + 1))
      (4 * (env.ctx.env.nLeaf + 1)) env.writeRegion fun _ s' =>
      Memory.WellFormed env.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ r ≤ env.ctx.env.nLeaf,
        readBitsAt env.ctx.env.streamBase (env.ctx.env.mmTabBitOff + r * env.ctx.env.hdrBits)
          env.ctx.env.hdrBits env.ctx.env.w s'.mem = env.ctx.env.spillRadix ^ r) ∧
      (∀ off width, (off + width ≤ env.ctx.env.mmTabBitOff ∨ mmSubTabOff env.ctx.env ≤ off) →
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s'.mem =
          readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s.mem) := by
  have hbd2 : mmSubTabOff env.ctx.env ≤ mmTablesEndOff env.ctx.env env.ctx.layout := by
    dsimp only [mmTablesEndOff, mmRelocOff, mmTransMetaOff, mmLookupEndOff]
    omega
  dsimp only [initPowKLoopProg]
  exact Memory.FramedTriple.iterate (w := env.ctx.env.w) (s := s) (body := initPowKStepProg)
    (safe := InitPowKStepPre) (d := env) (n := env.ctx.env.nLeaf + 1) (a₀ := (0, 1))
    (c := 4) (S := env.writeRegion)
    (fun k st t =>
      st = (k, env.ctx.env.spillRadix ^ min k env.ctx.env.nLeaf) ∧
      Memory.WellFormed env.ctx.env.w t ∧ t.frontier = s.frontier ∧
      (∀ r < k,
        readBitsAt env.ctx.env.streamBase (env.ctx.env.mmTabBitOff + r * env.ctx.env.hdrBits)
          env.ctx.env.hdrBits env.ctx.env.w t.mem = env.ctx.env.spillRadix ^ r) ∧
      (∀ off width, (off + width ≤ env.ctx.env.mmTabBitOff ∨ mmSubTabOff env.ctx.env ≤ off) →
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w t.mem =
          readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s.mem))
    ⟨by simp, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk st t ⟨hst, hwft, hfrt, hpowt, hdisjt⟩ _ => by
      subst hst
      have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
      have hmin : min k env.ctx.env.nLeaf = k := Nat.min_eq_left (by omega)
      have hpos : env.ctx.env.mmTabBitOff + k * env.ctx.env.hdrBits < env.writeEndBit := by
        have hlt_sub :
            env.ctx.env.mmTabBitOff + k * env.ctx.env.hdrBits < mmSubTabOff env.ctx.env := by
          dsimp only [mmSubTabOff]
          have := hv.hdrBits_pos
          have := StrideOmega.mul_add_le_of_lt (s := env.ctx.env.hdrBits) hk
          omega
        exact hlt_sub.trans_le (hbd2.trans (le_max_left _ _))
      have hw := writeBitsAt_init_ft hv_t hwft hv.hdrBits_le_w hpos
        (bitPos := env.ctx.env.mmTabBitOff + k * env.ctx.env.hdrBits)
        (width := env.ctx.env.hdrBits) (val := env.ctx.env.spillRadix ^ min k env.ctx.env.nLeaf)
      have hmem := initPowK_step_mem hv_t hwft hfrt hk hpowt hdisjt
      refine ⟨⟨X, rfl, hv_t, hwft, by omega, by rw [hmin]⟩, ?_⟩
      unfold initPowKStepProg
      framed_triple [hw]
      · exact ⟨by rw [hmin, Nat.min_eq_left (by omega : k + 1 ≤ env.ctx.env.nLeaf), pow_succ], hmem⟩
      · exact ⟨by
          rw [hmin, show k = env.ctx.env.nLeaf by omega]
          simp, hmem⟩)
    (fun _ t ⟨_, hwft, hfrt, hpowt, hdisjt⟩ _ =>
      ⟨hwft, hfrt, fun r hr => hpowt r (by omega), hdisjt⟩)

/-- Parameter-free Word-RAM program populating `powK[r] = spillRadix ^ r` for `0 ≤ r ≤ nLeaf`. -/
def initPowKProg (env : MinimapInitEnv) : Memory.Prog Unit := do
  let _ ← initPowKLoopProg ((env, 0, 1), env.ctx.env.nLeaf + 1)
  pure ()

/-- Precondition for `initPowKProg` and `initChooseProg` at word width `w`. -/
@[expose] def InitPowKPre (w : ℕ) (env : MinimapInitEnv) (s : Memory.State) : Prop :=
  ∃ X, env.ctx.env.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s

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
    have h64 : 64 ≤ 2 ^ d.ctx.env.w :=
      (by decide : 64 = 2 ^ 6).trans_le (Nat.pow_le_pow_right two_pos hv.six_le_w)
    try dsimp only [Fits]
    first | exact (initPowKLoopProg_framedTriple hv hwf).1 | omega

/-- `Memory.FramedTriple` specification of `initPowKProg`, writing `spillRadix ^ r` to `powK[r]`
for `r ≤ env.ctx.env.nLeaf` within `env.writeRegion` and leaving disjoint intervals outside
`[mmTabBitOff, mmSubTabOff)` unchanged. -/
theorem initPowKProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.ctx.env.w s) :
    Memory.FramedTriple env.ctx.env.w s (initPowKProg env) (initPowKCost env.ctx.env.nLeaf)
      env.writeRegion fun _ s' =>
      Memory.WellFormed env.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ r ≤ env.ctx.env.nLeaf,
        readBitsAt env.ctx.env.streamBase (env.ctx.env.mmTabBitOff + r * env.ctx.env.hdrBits)
          env.ctx.env.hdrBits env.ctx.env.w s'.mem = env.ctx.env.spillRadix ^ r) ∧
      (∀ off width, (off + width ≤ env.ctx.env.mmTabBitOff ∨ mmSubTabOff env.ctx.env ≤ off) →
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s'.mem =
          readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s.mem) := by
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
        ⟨env.ctx.env.streamBase,
          env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + j) * env.ctx.layout.subBits,
          env.ctx.layout.subBits, env.ctx.env.w⟩
      let p2 ← readBitsAtGenProg
        ⟨env.ctx.env.streamBase,
          env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + (j - 1)) * env.ctx.layout.subBits,
          env.ctx.layout.subBits, env.ctx.env.w⟩
      pure (p1 + p2)

private def ChooseValPre (w : ℕ) : MinimapInitEnv × (ℕ × ℕ) → Memory.State → Prop
  | (env, (m, j)), s =>
    ∃ X, env.ctx.env.w = w ∧ env.Valid X s.frontier ∧ m ≤ env.ctx.env.uLeaf ∧
      j ≤ env.ctx.env.nLeaf ∧
      (0 < m → 0 < j →
        readBitsAt env.ctx.env.streamBase
          (env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + j) * env.ctx.layout.subBits)
          env.ctx.layout.subBits w s.mem +
        readBitsAt env.ctx.env.streamBase
          (env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + (j - 1)) * env.ctx.layout.subBits)
          env.ctx.layout.subBits w s.mem < 2 ^ w)

private theorem choosePos_lt_chooseEndBit {env : MinimapInitEnv} {X fr m j : ℕ}
    (hv : env.Valid X fr) (hm : m ≤ env.ctx.env.uLeaf) (hj : j ≤ env.ctx.env.nLeaf) :
    env.chooseOff + (m * (env.ctx.env.nLeaf + 1) + j) * env.ctx.layout.subBits <
      env.chooseEndBit := by
  have := hv.subBits_pos
  have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := env.ctx.layout.subBits)
    (mul_add_lt_mul_bound (by omega : m < env.ctx.env.uLeaf + 1)
      (by omega : j < env.ctx.env.nLeaf + 1))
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
    have hm1 : m - 1 ≤ env.ctx.env.uLeaf := by omega
    have hj1 : j - 1 ≤ env.ctx.env.nLeaf := by omega
    have hpos1 := choosePos_lt_chooseEndBit hv hm1 hj
    have hpos2 := choosePos_lt_chooseEndBit hv hm1 hj1
    have hw_lt : 1 < 2 ^ env.ctx.env.w := (by decide : 1 < 2 ^ 1).trans_le
      (Nat.pow_le_pow_right two_pos hv.w_pos)
    have h0_lt : 0 < 2 ^ env.ctx.env.w := Nat.pow_pos two_pos
    have hcho := le_max_right (mmTablesEndOff env.ctx.env env.ctx.layout) env.chooseEndBit
    have := hv.subBits_pos
    have := hv.subBits_le_w
    have := Nat.lt_two_pow_self (n := env.ctx.env.w)
    have := hv.writeEndBit_fits
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := hv.two_mul_nLeaf_le_uLeaf
    have := hv.six_le_w
    have := hv.nLeaf_pos
    have := Nat.le_mul_of_pos_right ((m - 1) * (env.ctx.env.nLeaf + 1) + j) hv.subBits_pos
    have := Nat.le_mul_of_pos_right ((m - 1) * (env.ctx.env.nLeaf + 1) + (j - 1)) hv.subBits_pos
    repeat rw [clientState_readBitsAtGenProg] at *
    simp only [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits, MinimapInitEnv.writeEndBit] at *
    first
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.subBits_le_w,
          hpos1.trans_le hcho, hv.frontier_le⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.subBits_le_w,
          hpos2.trans_le hcho, hv.frontier_le⟩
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
    {m j : ℕ} (hv : env.Valid X s.frontier) (hm : m ≤ env.ctx.env.uLeaf)
    (hj : j ≤ env.ctx.env.nLeaf)
    (hprev : 0 < m → 0 < j →
      readBitsAt env.ctx.env.streamBase
        (env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + j) * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w s.mem = (m - 1).choose j ∧
      readBitsAt env.ctx.env.streamBase
        (env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + (j - 1)) * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w s.mem = (m - 1).choose (j - 1)) :
    Memory.FramedTriple env.ctx.env.w s (chooseValProg (env, (m, j))) 4 ∅ fun v t =>
      v = m.choose j ∧ t = s := by
  dsimp only [chooseValProg]
  have := hv.subBits_pos
  have hcho := le_max_right (mmTablesEndOff env.ctx.env env.ctx.layout) env.chooseEndBit
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte]
    exact (Memory.FramedTriple.pure (w := env.ctx.env.w) (s := s) (S := ∅)
      ⟨by simp, rfl⟩).mono (Nat.zero_le 4) fun _ _ => id
  · simp only [hj0, ↓reduceIte]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte]
      exact (Memory.FramedTriple.pure (w := env.ctx.env.w) (s := s) (S := ∅)
        ⟨(Nat.choose_eq_zero_of_lt (by omega)).symm, rfl⟩).mono (Nat.zero_le 4) fun _ _ => id
    · simp only [hm0, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hprev (by omega) (by omega)
      have hp1 := choosePos_lt_chooseEndBit hv (by omega : m - 1 ≤ env.ctx.env.uLeaf) hj
      have hp2 := choosePos_lt_chooseEndBit hv (by omega : m - 1 ≤ env.ctx.env.uLeaf)
        (by omega : j - 1 ≤ env.ctx.env.nLeaf)
      have hr1 := readBitsAtGenProg_framedTriple rfl hv.w_pos (hp1.trans_le hcho)
        hv.frontier_le (a := ⟨env.ctx.env.streamBase,
          env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + j) * env.ctx.layout.subBits,
          env.ctx.layout.subBits, env.ctx.env.w⟩)
      have hr2 := readBitsAtGenProg_framedTriple rfl hv.w_pos (hp2.trans_le hcho)
        hv.frontier_le (a := ⟨env.ctx.env.streamBase,
          env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + (j - 1)) * env.ctx.layout.subBits,
          env.ctx.layout.subBits, env.ctx.env.w⟩)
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
      (⟨env.ctx.env.streamBase,
        env.chooseOff + (m * (env.ctx.env.nLeaf + 1) + j) * env.ctx.layout.subBits,
        env.ctx.layout.subBits, env.ctx.env.w⟩, val)
    if j < env.ctx.env.nLeaf then pure (m, j + 1) else pure (m + 1, 0)

private theorem realizes_initChooseStep :
    Realizes .exact initChooseStepProg WordEncoding.encode WordEncoding.encode
      ChooseValPre (fun _ _ => 0) := by
  realize [realizes_chooseVal, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, m, j⟩
    obtain ⟨X, hew, hv, hm, hj, hadd⟩ := h
    subst hew
    have := hv.subBits_pos
    have hpos : env.chooseOff + (m * (env.ctx.env.nLeaf + 1) + j) * env.ctx.layout.subBits <
        env.chooseEndBit := choosePos_lt_chooseEndBit hv hm hj
    have hcho := le_max_right (mmTablesEndOff env.ctx.env env.ctx.layout) env.chooseEndBit
    have hbd_u : m + 1 ≤ env.chooseEndBit := by
      dsimp only [MinimapInitEnv.chooseEndBit]
      have h1 : m + 1 ≤ (env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1) := by stride_omega
      stride_omega
    have hbd_j : j + 1 ≤ env.chooseEndBit := by
      dsimp only [MinimapInitEnv.chooseEndBit]
      have h1 : j + 1 ≤ (env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1) := by stride_omega
      stride_omega
    have hwe : env.writeEndBit < 2 ^ env.ctx.env.w := hv.writeEndBit_fits
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := hv.nLeaf_pos
    have := hv.two_mul_nLeaf_le_uLeaf
    have := Nat.le_mul_of_pos_right (m * (env.ctx.env.nLeaf + 1) + j) hv.subBits_pos
    try rw [clientState_chooseValProg] at *
    dsimp only [BitAccessPre, Fits, MinimapInitEnv.writeEndBit] at *
    first
      | exact ⟨X, rfl, hv, hm, hj, hadd⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.subBits_le_w,
          hpos.trans_le hcho, hv.frontier_le⟩
      | omega

private def initChooseLoopProg : (MinimapInitEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((env, st₀), fuel) => iterate initChooseStepProg env fuel st₀

private theorem realizes_initChooseLoop :
    Realizes .exact initChooseLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((env, st₀), fuel) s =>
        iterationSafe initChooseStepProg ChooseValPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode
      realizes_initChooseStep fun _ s => by
    dsimp only [initChooseStepProg]
    rw [memoryCost_bind', memoryCost_bind', memoryCost_writeBitsAtGenProg]
    omega

private theorem div_mod_step {d k : ℕ} (hd : 0 < d) :
    (k + 1) / d = (if k % d + 1 < d then k / d else k / d + 1) ∧
    (k + 1) % d = (if k % d + 1 < d then k % d + 1 else 0) := by
  have hdm := Nat.div_add_mod' k d
  by_cases hlt : k % d + 1 < d
  · have h1 : k + 1 = k / d * d + (k % d + 1) := by omega
    simp only [hlt, ↓reduceIte]
    rw [h1, Nat.mul_add_div_of_lt _ hlt, Nat.mul_add_mod_of_lt hlt]
    exact ⟨rfl, rfl⟩
  · have hmod : k % d + 1 = d := by
      have := Nat.mod_lt k hd
      omega
    have h1 : k + 1 = (k / d + 1) * d + 0 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    simp only [hlt, ↓reduceIte]
    rw [h1, Nat.mul_add_div_of_lt _ hd, Nat.mul_add_mod_of_lt hd]
    exact ⟨rfl, rfl⟩

private theorem initChooseStep_pre {X : ℕ} {env : MinimapInitEnv} {t : Memory.State} {k : ℕ}
    (hv : env.Valid X t.frontier) (hk : k < (env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1))
    (hprev : 0 < k / (env.ctx.env.nLeaf + 1) → 0 < k % (env.ctx.env.nLeaf + 1) →
      readBitsAt env.ctx.env.streamBase
        (env.chooseOff + ((k / (env.ctx.env.nLeaf + 1) - 1) * (env.ctx.env.nLeaf + 1) +
          k % (env.ctx.env.nLeaf + 1)) * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w t.mem =
          (k / (env.ctx.env.nLeaf + 1) - 1).choose (k % (env.ctx.env.nLeaf + 1)) ∧
      readBitsAt env.ctx.env.streamBase
        (env.chooseOff + ((k / (env.ctx.env.nLeaf + 1) - 1) * (env.ctx.env.nLeaf + 1) +
          (k % (env.ctx.env.nLeaf + 1) - 1)) * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w t.mem =
          (k / (env.ctx.env.nLeaf + 1) - 1).choose (k % (env.ctx.env.nLeaf + 1) - 1))
    (hval_lt : (k / (env.ctx.env.nLeaf + 1)).choose (k % (env.ctx.env.nLeaf + 1)) <
      2 ^ env.ctx.layout.subBits) :
    ChooseValPre env.ctx.env.w
      (env, k / (env.ctx.env.nLeaf + 1), k % (env.ctx.env.nLeaf + 1)) t := by
  have hDp : 0 < env.ctx.env.nLeaf + 1 := Nat.succ_pos _
  have hm : k / (env.ctx.env.nLeaf + 1) ≤ env.ctx.env.uLeaf :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hDp).mpr hk)
  have hj : k % (env.ctx.env.nLeaf + 1) ≤ env.ctx.env.nLeaf := Nat.lt_succ_iff.mp (Nat.mod_lt k hDp)
  refine ⟨X, rfl, hv, hm, hj, fun hm0 hj0 => ?_⟩
  rw [(hprev hm0 hj0).1, (hprev hm0 hj0).2]
  have hc := (Nat.choose_succ_succ (k / (env.ctx.env.nLeaf + 1) - 1)
    (k % (env.ctx.env.nLeaf + 1) - 1)).symm
  have h1 : (k / (env.ctx.env.nLeaf + 1) - 1) + 1 = k / (env.ctx.env.nLeaf + 1) := by omega
  have h2 : (k % (env.ctx.env.nLeaf + 1) - 1) + 1 = k % (env.ctx.env.nLeaf + 1) := by omega
  simp only [Nat.succ_eq_add_one] at hc
  rw [h1, h2, Nat.add_comm] at hc
  rw [hc]
  exact hval_lt.trans_le (Nat.pow_le_pow_right two_pos hv.subBits_le_w)

private theorem initChooseStep_upd {X : ℕ} {env : MinimapInitEnv} {s : Memory.State} {k : ℕ}
    (hv : env.Valid X s.frontier)
    (hcht : ∀ idx < k,
      readBitsAt env.ctx.env.streamBase (env.chooseOff + idx * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w s.mem =
          (idx / (env.ctx.env.nLeaf + 1)).choose (idx % (env.ctx.env.nLeaf + 1)))
    (hval_lt : (k / (env.ctx.env.nLeaf + 1)).choose (k % (env.ctx.env.nLeaf + 1)) <
      2 ^ env.ctx.layout.subBits)
    (idx : ℕ) (hidx : idx < k + 1) :
    readBitsAt env.ctx.env.streamBase (env.chooseOff + idx * env.ctx.layout.subBits)
      env.ctx.layout.subBits env.ctx.env.w
      (writeBitsAt env.ctx.env.streamBase (env.chooseOff + k * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w s.mem
        ((k / (env.ctx.env.nLeaf + 1)).choose (k % (env.ctx.env.nLeaf + 1)))) =
      (idx / (env.ctx.env.nLeaf + 1)).choose (idx % (env.ctx.env.nLeaf + 1)) := by
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hidx) with rfl | hidx_lt
  · exact readBitsAt_writeBitsAt_self _ _ _ _ _ hval_lt
  · have hdisj := StrideOmega.mul_add_le_of_lt (s := env.ctx.layout.subBits) hidx_lt
    exact (readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by omega) s.mem _).trans
      (hcht idx hidx_lt)

private theorem initChooseStepProg_ft {X D : ℕ} {env : MinimapInitEnv} {s₀ t : Memory.State}
    (hv : env.Valid X s₀.frontier) (hD : D = env.ctx.env.nLeaf + 1) {k : ℕ}
    (hk : k < (env.ctx.env.uLeaf + 1) * D)
    (hwft : Memory.WellFormed env.ctx.env.w t) (hfrt : t.frontier = s₀.frontier)
    (hcht : ∀ idx < k,
      readBitsAt env.ctx.env.streamBase (env.chooseOff + idx * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w t.mem = (idx / D).choose (idx % D))
    (hdisjt : ∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
      readBitsAt env.ctx.env.streamBase off width env.ctx.env.w t.mem =
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s₀.mem) :
    ChooseValPre env.ctx.env.w (env, k / D, k % D) t ∧
    Memory.FramedTriple env.ctx.env.w t (initChooseStepProg (env, k / D, k % D)) 8 env.writeRegion
      fun st' t' =>
      st' = ((k + 1) / D, (k + 1) % D) ∧ Memory.WellFormed env.ctx.env.w t' ∧
      t'.frontier = s₀.frontier ∧
      (∀ idx < k + 1,
        readBitsAt env.ctx.env.streamBase (env.chooseOff + idx * env.ctx.layout.subBits)
          env.ctx.layout.subBits env.ctx.env.w t'.mem = (idx / D).choose (idx % D)) ∧
      (∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w t'.mem =
          readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s₀.mem) := by
  subst hD
  have hDp : 0 < env.ctx.env.nLeaf + 1 := Nat.succ_pos _
  have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
  have := hv.subBits_pos
  have hm : k / (env.ctx.env.nLeaf + 1) ≤ env.ctx.env.uLeaf :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hDp).mpr hk)
  have hj : k % (env.ctx.env.nLeaf + 1) ≤ env.ctx.env.nLeaf := Nat.lt_succ_iff.mp (Nat.mod_lt k hDp)
  have hk_eq := Nat.div_add_mod' k (env.ctx.env.nLeaf + 1)
  have hprev : 0 < k / (env.ctx.env.nLeaf + 1) → 0 < k % (env.ctx.env.nLeaf + 1) →
      readBitsAt env.ctx.env.streamBase
        (env.chooseOff + ((k / (env.ctx.env.nLeaf + 1) - 1) * (env.ctx.env.nLeaf + 1) +
          k % (env.ctx.env.nLeaf + 1)) * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w t.mem =
          (k / (env.ctx.env.nLeaf + 1) - 1).choose (k % (env.ctx.env.nLeaf + 1)) ∧
      readBitsAt env.ctx.env.streamBase
        (env.chooseOff + ((k / (env.ctx.env.nLeaf + 1) - 1) * (env.ctx.env.nLeaf + 1) +
          (k % (env.ctx.env.nLeaf + 1) - 1)) * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w t.mem =
          (k / (env.ctx.env.nLeaf + 1) - 1).choose (k % (env.ctx.env.nLeaf + 1) - 1) := by
    intro hm0 hj0
    have hj_lt := Nat.mod_lt k hDp
    have hi1 : (k / (env.ctx.env.nLeaf + 1) - 1) * (env.ctx.env.nLeaf + 1) +
        k % (env.ctx.env.nLeaf + 1) < k := by stride_omega
    have hr1 : k % (env.ctx.env.nLeaf + 1) - 1 < env.ctx.env.nLeaf + 1 := by omega
    exact ⟨(hcht _ hi1).trans (by rw [Nat.mul_add_div_of_lt _ hj_lt, Nat.mul_add_mod_of_lt hj_lt]),
      (hcht _ (by omega)).trans (by rw [Nat.mul_add_div_of_lt _ hr1, Nat.mul_add_mod_of_lt hr1])⟩
  have hcv := chooseValProg_framedTriple hv_t hm hj hprev
  have hbd1 := StrideOmega.mul_add_le_of_lt (s := env.ctx.layout.subBits) hk
  have hpos_le :
      env.chooseOff + k * env.ctx.layout.subBits + env.ctx.layout.subBits ≤ env.chooseEndBit := by
    dsimp only [MinimapInitEnv.chooseEndBit]
    omega
  have hpos : env.chooseOff + k * env.ctx.layout.subBits < env.writeEndBit := by
    have := le_max_right (mmTablesEndOff env.ctx.env env.ctx.layout) env.chooseEndBit
    dsimp only [MinimapInitEnv.writeEndBit] at *
    omega
  have hw := writeBitsAt_init_ft hv_t hwft hv.subBits_le_w hpos
    (width := env.ctx.layout.subBits) (bitPos := env.chooseOff + k * env.ctx.layout.subBits)
    (val := (k / (env.ctx.env.nLeaf + 1)).choose (k % (env.ctx.env.nLeaf + 1)))
  have hval_lt : (k / (env.ctx.env.nLeaf + 1)).choose (k % (env.ctx.env.nLeaf + 1)) <
      2 ^ env.ctx.layout.subBits :=
    (((Nat.choose_le_choose _ hm).trans
      (Cslib.choose_le_choose_of_le_of_le_half (n := env.ctx.env.uLeaf) hj (by
        have := hv.two_mul_nLeaf_le_uLeaf
        omega))).trans_eq
      hv.chooseUn_eq.symm).trans_lt hv.chooseUn_lt_pow
  refine ⟨initChooseStep_pre hv_t hk hprev hval_lt, ?_⟩
  unfold initChooseStepProg
  simp only [hk_eq]
  obtain ⟨hd1, hd2⟩ := div_mod_step hDp (k := k)
  by_cases hlt : k % (env.ctx.env.nLeaf + 1) < env.ctx.env.nLeaf <;> simp only [hlt, ↓reduceIte] <;>
    framed_triple [hcv, hw] <;> exact ⟨Prod.ext (hd1.trans (by split_ifs <;> omega)).symm
      (hd2.trans (by split_ifs <;> omega)).symm, hwft.writeBitsAt hv.subBits_le_w _, hfrt,
      initChooseStep_upd hv_t hcht hval_lt, fun off wid h =>
        (readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by omega) t.mem _).trans (hdisjt off wid h)⟩

private theorem initChooseLoopProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.ctx.env.w s) :
    iterationSafe initChooseStepProg ChooseValPre env.ctx.env.w env
      ((env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1)) (0, 0) s ∧
    Memory.FramedTriple env.ctx.env.w s
      (initChooseLoopProg ((env, 0, 0), (env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1)))
      (8 * ((env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1))) env.writeRegion fun _ s' =>
      Memory.WellFormed env.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      ChooseTabRep env.ctx.env env.ctx.layout env.chooseOff s'.mem ∧
      (∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s'.mem =
          readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s.mem) := by
  set D := env.ctx.env.nLeaf + 1
  have hD : 0 < D := Nat.succ_pos _
  dsimp only [initChooseLoopProg]
  exact Memory.FramedTriple.iterate (w := env.ctx.env.w) (s := s) (body := initChooseStepProg)
    (safe := ChooseValPre) (d := env) (n := (env.ctx.env.uLeaf + 1) * D) (a₀ := (0, 0)) (c := 8)
    (S := env.writeRegion)
    (fun k st t =>
      st = (k / D, k % D) ∧ Memory.WellFormed env.ctx.env.w t ∧ t.frontier = s.frontier ∧
      (∀ idx < k, readBitsAt env.ctx.env.streamBase (env.chooseOff + idx * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w t.mem = (idx / D).choose (idx % D)) ∧
      (∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w t.mem =
          readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s.mem))
    ⟨by simp, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk st t ⟨hst, hwft, hfrt, hcht, hdisjt⟩ _ => by
      subst hst
      exact initChooseStepProg_ft hv rfl hk hwft hfrt hcht hdisjt)
    (fun _ t ⟨_, hwft, hfrt, hcht, hdisjt⟩ _ =>
      ⟨hwft, hfrt, ⟨fun m hm j hj => by
        have hj_lt : j < D := by omega
        have h1 := hcht (m * D + j)
          (mul_add_lt_mul_bound (by omega : m < env.ctx.env.uLeaf + 1) hj_lt)
        rwa [Nat.mul_add_div_of_lt _ hj_lt, Nat.mul_add_mod_of_lt hj_lt] at h1⟩, hdisjt⟩)

/-- Parameter-free Word-RAM program populating `chooseTab` at `env.chooseOff`. -/
def initChooseProg (env : MinimapInitEnv) : Memory.Prog Unit := do
  let _ ← initChooseLoopProg ((env, 0, 0), (env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1))
  pure ()

/-- Uniform parameter-free `Realizes .exact` certificate for `initChooseProg`. -/
theorem realizes_initChoose :
    Realizes .exact initChooseProg WordEncoding.encode WordEncoding.encode
      InitPowKPre (fun _ _ => 0) := by
  realize [realizes_initChooseLoop]
  all_goals
    clear hwords
    obtain ⟨X, hew, hv, hwf⟩ := h
    subst hew
    have hmul : (d.ctx.env.uLeaf + 1) * (d.ctx.env.nLeaf + 1) < 2 ^ d.ctx.env.w := by
      have h1 :=
        Nat.le_mul_of_pos_right ((d.ctx.env.uLeaf + 1) * (d.ctx.env.nLeaf + 1)) hv.subBits_pos
      have := le_max_right (mmTablesEndOff d.ctx.env d.ctx.layout) d.chooseEndBit
      have := hv.writeEndBit_fits
      dsimp only [MinimapInitEnv.writeEndBit, MinimapInitEnv.chooseEndBit, Fits] at *
      omega
    have h1u : d.ctx.env.uLeaf + 1 ≤ (d.ctx.env.uLeaf + 1) * (d.ctx.env.nLeaf + 1) := by
      stride_omega
    have h1n : d.ctx.env.nLeaf + 1 ≤ (d.ctx.env.uLeaf + 1) * (d.ctx.env.nLeaf + 1) := by
      stride_omega
    have := hv.uLeaf_add_nLeaf_lt_pow
    try dsimp only [Fits]
    first | exact (initChooseLoopProg_framedTriple hv hwf).1 | omega

/-- `Memory.FramedTriple` specification of `initChooseProg`, establishing `ChooseTabRep` within
`env.writeRegion` and leaving disjoint intervals outside `[chooseOff, chooseEndBit)` unchanged. -/
theorem initChooseProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.ctx.env.w s) :
    Memory.FramedTriple env.ctx.env.w s (initChooseProg env)
      (initChooseCost env.ctx.env.uLeaf env.ctx.env.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      ChooseTabRep env.ctx.env env.ctx.layout env.chooseOff s'.mem ∧
      (∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s'.mem =
          readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s.mem) := by
  have hlp := (initChooseLoopProg_framedTriple hv hwf).2
  unfold initChooseProg initChooseCost
  exact Memory.FramedTriple.call (c₂ := 0) hlp Set.Subset.rfl
    fun _ _ h _ => Memory.FramedTriple.pure h

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
