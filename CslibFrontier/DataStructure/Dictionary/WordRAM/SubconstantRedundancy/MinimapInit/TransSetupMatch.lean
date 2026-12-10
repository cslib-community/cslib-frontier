/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtables
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpLayout
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Ring

/-!
# Shared `Minimap` Transition Setup, Ranking, and Round Matching on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, §3.4, Lemma 3.7](https://arxiv.org/html/2310.20536v1#S3.SS4)), compiling and
verifying Stage 5a over `MinimapBaseSubEnv`:
clearing scratch round buffers (`transClearBufLoopProg`), reading post-replacement subset elements
(`readTransElemProg`), setting and ranking the replacement subset `S' = (S \ {xOld}) ∪ {xNew}`
into active-bitmask position and rank indices (`setupSPrimeActProg`), and running single-round
post-replacement ball matching into `buf` (`transMatchLoopProg`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transClearBufStepProg`,
  `TransClearBufStepPre`, `transClearBufLoopProg`: scratch buffer zeroing step, precondition, and
  loop.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.readTransElemProg`,
  `ReadTransElemPre`: post-replacement subset element lookup program and precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.setupSPrimeActProg`,
  `SetupSPrimeActPre`, `sPrimeElemEquiv`: active-bitmask setup/ranking program for
  `S' = (S \ {xOld}) ∪ {xNew}`, precondition, and bijection (`Equiv`).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transMatchStepProg`,
  `TransMatchStepPre`, `transMatchLoopProg`: single-round post-replacement matching step,
  precondition, and loop.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_transClearBufLoop`,
  `transClearBufLoopProg_ft`: `Realizes .exact` and `Memory.FramedTriple` for zeroing `buf`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_readTransElem`,
  `readTransElemProg_ft`, `clientState_readTransElem`, `clientResult_readTransElem_lt`:
  realization, framed triple, state-preservation, and universe bound for `readTransElemProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_setupSPrimeAct`,
  `setupSPrimeActProg_ft`, `sPrime_card_eq`, `sPrimeElemEquiv_apply_val`: realization and
  framed triple for active setup and ranking of `S'`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_transMatchLoop`,
  `transMatchLoopProg_ft`, `frontier_transMatchStep`, `memoryCost_transMatchStep_pos`,
  `clientResult_transMatchStep`: realization, framed triple, frontier/cost/return specs for
  `transMatchLoopProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp (mul_add_lt_mul_bound)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.Tactic
open Finset

attribute [local wram_arith] MinimapBaseSubEnv.bufEndBit MinimapBaseSubEnv.writeEndBit
  MinimapBaseSubEnv.endBit MinimapScanEnv.schemeEndBit MinimapScanEnv.actEndBit
  MinimapScanEnv.writeEndBit MinimapScanEnv.endBit MinimapElemEnv.writeEndBit
  MinimapElemEnv.elemEndBit MinimapInitEnv.chooseEndBit MinimapInitEnv.writeEndBit
  mmTablesEndOff mmRelocOff mmTransMetaOff mmLookupEndOff mmSubTabOff DisjointIntervals
  MinimapBaseSubEnv.chooseUn MinimapBaseSubEnv.idBits MinimapBaseSubEnv.elemOff
  MinimapBaseSubEnv.actOff MinimapBaseSubEnv.schemeOff MinimapBaseSubEnv.bufOff

/-! ### 1. Layout bounds, act/buffer clearing, and transition element lookup -/

private theorem base_frontier_writeEnd {env : MinimapBaseSubEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : env.mm.streamBase + packedWords env.writeEndBit 1 env.mm.w ≤ fr :=
  (Nat.add_le_add_left
    (BitPackedArray.packedWords_mono (le_max_left env.writeEndBit env.scan.schemeEndBit)
      (le_refl 1)) _).trans hv.baseFrontier_le

private theorem base_slotBits_le_w {env : MinimapBaseSubEnv} {X fr : ℕ} (hv : env.Valid X fr) :
    env.rep.slotBits ≤ env.mm.w :=
  hv.three_slotBits_le_w.trans' (Nat.le_mul_of_pos_left _ (by decide))

private theorem base_actEnd_le_writeEnd (env : MinimapBaseSubEnv) :
    env.scan.actEndBit ≤ env.writeEndBit :=
  (le_max_right _ _).trans (le_max_left _ _)

private theorem base_chooseEnd_le_writeEnd (env : MinimapBaseSubEnv) :
    env.scan.elem.base.chooseEndBit ≤ env.writeEndBit :=
  (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))

private theorem base_elemEnd_le_writeEnd (env : MinimapBaseSubEnv) :
    env.scan.elem.elemEndBit ≤ env.writeEndBit :=
  (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))

private theorem base_bufEnd_le_writeEnd (env : MinimapBaseSubEnv) :
    env.bufEndBit ≤ env.writeEndBit := le_max_right _ _

private theorem base_writeEnd_le_endBit (env : MinimapBaseSubEnv) :
    env.writeEndBit ≤ env.endBit := le_max_left _ _

private theorem base_schemeEnd_le_endBit (env : MinimapBaseSubEnv) :
    env.scan.schemeEndBit ≤ env.endBit := le_max_right _ _

private theorem strided_entry_lt {base n₁ n₂ w bnd i₁ i₂ : ℕ} (hi₁ : i₁ < n₁) (hi₂ : i₂ < n₂)
    (hw : 0 < w) (hb : base + n₁ * n₂ * w ≤ bnd) : base + (i₁ * n₂ + i₂) * w < bnd := by
  have := StrideOmega.mul_add_le_of_lt (s := n₂) hi₁
  have := StrideOmega.mul_add_le_of_lt (s := w) (by omega : i₁ * n₂ + i₂ < n₁ * n₂)
  omega

private theorem base_act_entry_lt_writeEnd (env : MinimapBaseSubEnv) {z : ℕ}
    (hz : z < env.mm.uLeaf + env.mm.nLeaf) : env.actOff + z < env.writeEndBit :=
  (Nat.add_lt_add_left hz env.actOff).trans_le (base_actEnd_le_writeEnd env)

private theorem base_act_entry_lt (env : MinimapBaseSubEnv) {z : ℕ}
    (hz : z < env.mm.uLeaf + env.mm.nLeaf) : env.actOff + z < env.endBit :=
  (base_act_entry_lt_writeEnd env hz).trans_le (base_writeEnd_le_endBit env)

private theorem base_elem_entry_lt {env : MinimapBaseSubEnv} {X fr subIdx r : ℕ}
    (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn) (hr : r < env.mm.nLeaf) :
    env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits < env.endBit :=
  strided_entry_lt hsub hr hv.toElemValid.idBits_pos
    ((base_elemEnd_le_writeEnd env).trans (base_writeEnd_le_endBit env))

private theorem base_choose_entry_lt {env : MinimapBaseSubEnv} {X fr u remK : ℕ}
    (hv : env.Valid X fr) (hu : u < env.mm.uLeaf + 1) (hrem : remK < env.mm.nLeaf + 1) :
    env.scan.elem.base.chooseOff + (u * (env.mm.nLeaf + 1) + remK) * env.rep.subBits <
      env.endBit :=
  strided_entry_lt hu hrem hv.toInitValid.subBits_pos
    ((base_chooseEnd_le_writeEnd env).trans (base_writeEnd_le_endBit env))

private theorem base_buf_entry_lt {env : MinimapBaseSubEnv} {X fr r : ℕ} (hv : env.Valid X fr)
    (hr : r < env.mm.nLeaf) : env.bufOff + r * env.rep.slotBits < env.writeEndBit := by
  have := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hr
  have := hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos
  have := base_bufEnd_le_writeEnd env
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  wram_omega

private theorem base_scheme_entry_lt (env : MinimapBaseSubEnv) {rnd z : ℕ}
    (hrnd : rnd < env.mm.uLeaf) (hz : z < env.mm.uLeaf + env.mm.nLeaf) :
    env.schemeOff + (rnd * (env.mm.uLeaf + env.mm.nLeaf) + z) * (env.idBits + 1) < env.endBit :=
  strided_entry_lt hrnd hz (Nat.succ_pos _) (base_schemeEnd_le_endBit env)

private theorem base_read_ft {env : MinimapBaseSubEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) {bitPos width : ℕ} (hpos : bitPos < env.endBit) :
    Memory.FramedTriple env.mm.w s (readBitsAtGenProg ⟨env.mm.streamBase, bitPos, width, env.mm.w⟩)
      2 ∅ fun r t => r = readBitsAt env.mm.streamBase bitPos width env.mm.w s.mem ∧ t = s :=
  readBitsAtGenProg_framedTriple rfl hv.w_pos hpos hv.baseFrontier_le

private theorem base_write_ft {env : MinimapBaseSubEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    {bitPos width val : ℕ} (hkw : width ≤ env.mm.w) (hpos : bitPos < env.writeEndBit) :
    Memory.FramedTriple env.mm.w s
      (writeBitsAtGenProg (⟨env.mm.streamBase, bitPos, width, env.mm.w⟩, val)) 4 env.writeRegion
      fun r t =>
        r = () ∧ t = ⟨writeBitsAt env.mm.streamBase bitPos width env.mm.w s.mem val, s.frontier⟩ :=
  writeBitsAtGenProg_framedTriple_unit hkw hpos hwf (base_frontier_writeEnd hv)

private def clearActOnlyStepProg : MinimapBaseSubEnv × ℕ → Memory.Prog ℕ
  | (env, u) => do
    writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + u, 1, env.mm.w⟩, 0)
    pure (u + 1)

private def ClearActOnlyStepPre (w : ℕ) : MinimapBaseSubEnv × ℕ → Memory.State → Prop
  | (env, u), s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ u < env.mm.uLeaf

private theorem realizes_clearActOnlyStep :
    Realizes .exact clearActOnlyStepProg WordEncoding.encode WordEncoding.encode
      ClearActOnlyStepPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, u⟩
    obtain ⟨X, hew, hv, hu⟩ := h
    subst hew
    have hw1 : 1 < 2 ^ env.mm.w := (by decide : 1 < 2 ^ 1).trans_le
      (Nat.pow_le_pow_right two_pos hv.w_pos)
    have hfr := base_frontier_writeEnd hv
    have := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv.uLeaf_add_nLeaf_lt_pow
    have := hv.six_le_w
    have := hv.nLeaf_pos
    have := hv.baseEndBit_fits
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm] at *
    first
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, by omega, by wram_omega, hfr⟩
      | wram_omega

private def clearActOnlyLoopProg : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, u₀), fuel) => iterate clearActOnlyStepProg env fuel u₀

private theorem realizes_clearActOnlyLoop :
    Realizes .exact clearActOnlyLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((env, u₀), fuel) s =>
        iterationSafe clearActOnlyStepProg ClearActOnlyStepPre w env fuel u₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_clearActOnlyStep
    fun _ _ => by prog_cost [clearActOnlyStepProg, memoryCost_writeBitsAtGenProg]

private theorem clearActOnlyLoopProg_ft {X : ℕ} {env : MinimapBaseSubEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s) :
    iterationSafe clearActOnlyStepProg ClearActOnlyStepPre env.mm.w env env.mm.uLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (clearActOnlyLoopProg ((env, 0), env.mm.uLeaf))
      (4 * env.mm.uLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u < env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u) 1 env.mm.w s'.mem = 0) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.actOff + env.mm.uLeaf ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  dsimp only [clearActOnlyLoopProg]
  refine Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := clearActOnlyStepProg)
    (safe := ClearActOnlyStepPre) (d := env) (n := env.mm.uLeaf) (a₀ := 0) (c := 4)
    (S := env.writeRegion)
    (fun k r t => r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ u < k, readBitsAt env.mm.streamBase (env.actOff + u) 1 env.mm.w t.mem = 0) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.actOff + env.mm.uLeaf ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w t.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem))
    ⟨rfl, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk r t ⟨hr, hwft, hfrt, hu, hd⟩ _ => by
      subst r
      have hvt : env.Valid X t.frontier := hfrt.symm ▸ hv
      have h1w : 1 ≤ env.mm.w := Nat.le_trans (by decide) hv.six_le_w
      have hst := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwft h1w
        (Nat.le_add_right _ _) (by omega : env.actOff + k + 1 ≤ env.actOff + env.mm.uLeaf)
        (val := 0)
      have hwr := base_write_ft hvt hwft h1w
        (base_act_entry_lt_writeEnd env (hk.trans_le (Nat.le_add_right _ _)))
        (bitPos := env.actOff + k) (width := 1) (val := 0)
      refine ⟨⟨X, rfl, hvt, hk⟩, ?_⟩
      unfold clearActOnlyStepProg
      framed_triple [hwr]
      refine ⟨rfl, hst.1, hfrt, fun u huk => ?_, fun off wid d =>
        (hst.2.2.2.2 off wid d).trans (hd off wid d)⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp huk) with heq | hlt
      · subst heq
        exact hst.2.2.1 (Nat.pow_pos two_pos)
      · rw [hst.2.2.2.1 _ _ (Or.inl (by omega))]
        exact hu u hlt)
    (fun _ t ⟨_, hwft, hfrt, hu, hd⟩ _ => ⟨hwft, hfrt, hu, hd⟩)

/-- Word-RAM step zeroing entry `r` of scratch buffer `buf`. -/
def transClearBufStepProg : MinimapBaseSubEnv × ℕ → Memory.Prog ℕ
  | (env, r) => do
    writeBitsAtGenProg (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits,
      env.rep.slotBits, env.mm.w⟩, 0)
    pure (r + 1)

/-- Safety precondition for `transClearBufStepProg` at machine word width `w`. -/
@[expose] def TransClearBufStepPre (w : ℕ) : MinimapBaseSubEnv × ℕ → Memory.State → Prop
  | (env, r), s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ r < env.mm.nLeaf

private theorem realizes_transClearBufStep :
    Realizes .exact transClearBufStepProg WordEncoding.encode WordEncoding.encode
      TransClearBufStepPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, r⟩
    obtain ⟨X, hew, hv, hr⟩ := h
    subst hew
    have hfr := base_frontier_writeEnd hv
    have := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hv.uLeaf_add_nLeaf_lt_pow
    have hsb := base_slotBits_le_w hv
    have := hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos
    have hbd := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hr
    have := hv.baseEndBit_fits
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    first
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hsb, by wram_omega, hfr⟩
      | wram_omega

/-- Bounded loop zeroing `fuel` entries of scratch buffer `buf` from index `r₀`. -/
@[expose] def transClearBufLoopProg : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, r₀), fuel) => iterate transClearBufStepProg env fuel r₀

/-- Uniform `Realizes .exact` certificate for `transClearBufLoopProg`. -/
theorem realizes_transClearBufLoop :
    Realizes .exact transClearBufLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((env, r₀), fuel) s =>
        iterationSafe transClearBufStepProg TransClearBufStepPre w env fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_transClearBufStep
    fun _ _ => by prog_cost [transClearBufStepProg, memoryCost_writeBitsAtGenProg]

/-- `Memory.FramedTriple` specification for `transClearBufLoopProg`, zeroing `buf[0..nLeaf)` in
cost `4 * nLeaf` within `env.writeRegion`. -/
theorem transClearBufLoopProg_ft {X : ℕ} {env : MinimapBaseSubEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s) :
    iterationSafe transClearBufStepProg TransClearBufStepPre env.mm.w env env.mm.nLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (transClearBufLoopProg ((env, 0), env.mm.nLeaf))
      (4 * env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ r < env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits)
          env.rep.slotBits env.mm.w s'.mem = 0) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  dsimp only [transClearBufLoopProg]
  refine Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := transClearBufStepProg)
    (safe := TransClearBufStepPre) (d := env) (n := env.mm.nLeaf) (a₀ := 0) (c := 4)
    (S := env.writeRegion)
    (fun k r t => r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ i < k, readBitsAt env.mm.streamBase (env.bufOff + i * env.rep.slotBits)
        env.rep.slotBits env.mm.w t.mem = 0) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w t.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem))
    ⟨rfl, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk r t ⟨hr, hwft, hfrt, hi, hd⟩ _ => by
      subst r
      have hvt : env.Valid X t.frontier := hfrt.symm ▸ hv
      have hsb := base_slotBits_le_w hv
      have hmul := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hk
      have h2l := hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos
      have hst := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwft hsb
        (Nat.le_add_right _ _) (by
          dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.bufEndBit]
            at hmul ⊢
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left hmul _ :
          env.bufOff + k * env.rep.slotBits + env.rep.slotBits ≤ env.bufEndBit) (val := 0)
      have hwr := base_write_ft hvt hwft hsb (base_buf_entry_lt hvt hk)
        (bitPos := env.bufOff + k * env.rep.slotBits) (width := env.rep.slotBits) (val := 0)
      refine ⟨⟨X, rfl, hvt, hk⟩, ?_⟩
      unfold transClearBufStepProg
      framed_triple [hwr]
      refine ⟨rfl, hst.1, hfrt, fun i hik => ?_, fun off wid d =>
        (hst.2.2.2.2 off wid d).trans (hd off wid d)⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hik) with heq | hlt
      · subst heq
        exact hst.2.2.1 (Nat.pow_pos two_pos)
      · rw [hst.2.2.2.1 _ _ (by
          have hdis := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) (by omega : i < k)
          dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hdis ⊢
          rw [Nat.add_assoc]
          exact Or.inl (Nat.add_le_add_left hdis _))]
        exact hi i hlt)
    (fun _ t ⟨_, hwft, hfrt, hi, hd⟩ _ => ⟨hwft, hfrt, hi, hd⟩)

/-- Word-RAM helper returning position `r` of post-replacement subset `S' = (S \ {xOld}) ∪ {xNew}`
(`xNew` when `r = rOld`, otherwise `elemTab[subIdx * nLeaf + r]`). -/
def readTransElemProg : (((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((env, subIdx), rOld), xNew), r) =>
    if r = rOld then pure xNew
    else readBitsAtGenProg ⟨env.mm.streamBase,
      env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits, env.idBits, env.mm.w⟩

/-- Safety precondition for `readTransElemProg` at machine word width `w`. -/
@[expose] def ReadTransElemPre (w : ℕ) : (((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ) × ℕ →
    Memory.State → Prop
  | ((((env, subIdx), _), xNew), r), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ subIdx < env.chooseUn ∧
      r < env.mm.nLeaf ∧ xNew < env.mm.uLeaf

/-- Uniform `Realizes .exact` certificate for `readTransElemProg`. -/
theorem realizes_readTransElem :
    Realizes .exact readTransElemProg WordEncoding.encode WordEncoding.encode
      ReadTransElemPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨⟨⟨env, subIdx⟩, rOld⟩, xNew⟩, r⟩
    obtain ⟨X, hew, hv, hsub, hr, hx⟩ := h
    subst hew
    have hel_end := base_elem_entry_lt hv hsub hr
    have hel_fits := hel_end.trans hv.baseEndBit_fits
    have := Nat.le_mul_of_pos_right (subIdx * env.mm.nLeaf + r) hv.toElemValid.idBits_pos
    have := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv.uLeaf_add_nLeaf_lt_pow
    have := hv.toElemValid.idBits_pos
    have := hv.idBits_succ_le_w
    have := Nat.lt_two_pow_self (n := env.mm.w)
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
      MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.elemOff] at *
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, by omega, hel_end, hv.baseFrontier_le⟩
      | exact hel_fits
      | omega

/-- `readTransElemProg` leaves memory state unchanged. -/
theorem clientState_readTransElem (d : (((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ) × ℕ)
    (s : Memory.State) : (Memory.spec 0).clientState s (readTransElemProg d) = s := by
  rcases d with ⟨⟨⟨⟨env, subIdx⟩, rOld⟩, xNew⟩, r⟩
  dsimp only [readTransElemProg]
  split_ifs
  · rfl
  · rw [clientState_readBitsAtGenProg]

/-- The element identifier returned by `readTransElemProg` lies strictly below `env.mm.uLeaf`. -/
theorem clientResult_readTransElem_lt {X subIdx rOld xNew r : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hx : xNew < env.mm.uLeaf) :
    (Memory.spec 0).clientResult s (readTransElemProg ((((env, subIdx), rOld), xNew), r)) <
      env.mm.uLeaf := by
  dsimp only [readTransElemProg]
  split_ifs
  · rw [StateTransitionSpec.clientResult_pure]
    exact hx
  · simpa only [clientResult_readBitsAtGenProg] using hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _

/-- `Memory.FramedTriple` specification for `readTransElemProg`, returning `xNew` when `r = rOld`
and `(S.orderEmbOfFin _ ⟨r, hr⟩).val` otherwise in cost `2` with footprint `∅`. -/
theorem readTransElemProg_ft {X subIdx rOld xNew r : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn)
    (hr : r < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let out := if r = rOld then xNew else (S.val.orderEmbOfFin S.property ⟨r, hr⟩).val
    Memory.FramedTriple env.mm.w s (readTransElemProg ((((env, subIdx), rOld), xNew), r))
      2 ∅ fun res s' => res = out ∧ s' = s := by
  intro si S out
  dsimp only [readTransElemProg, out]
  by_cases heq : r = rOld
  · simp only [heq, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · simp only [heq, ↓reduceIte]
    have hsi : si.val < env.scan.elem.base.chooseUn := by
      rw [hv.chooseUn_eq]
      exact si.isLt
    have hb := env.scan.elem.elemEntry_bounds hsi hr
    have hpos : env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits < env.endBit := by
      have := hv.toElemValid.idBits_pos
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
      wram_omega
    exact (base_read_ft hv hpos).mono le_rfl fun _ _ h =>
      ⟨h.1.trans (helem si ⟨r, hr⟩), h.2⟩

/-! ### 2. Active-subset ranking (`rankActLoopProg`) and replacement setup (`setupSPrimeActProg`) -/

private def rankActStepProg : (MinimapBaseSubEnv × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) →
    Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | ((env, xNew), ((u, remK), (rankAcc, rankX))) => do
    let b ← readBitsAtGenProg ⟨env.mm.streamBase, env.actOff + u, 1, env.mm.w⟩
    if b = 1 then do
      let ch ← readBitsAtGenProg ⟨env.mm.streamBase,
        env.scan.elem.base.chooseOff +
          ((env.mm.uLeaf - 1 - u) * (env.mm.nLeaf + 1) + remK) * env.rep.subBits,
        env.rep.subBits, env.mm.w⟩
      let rankX' ← pure (if u = xNew then env.mm.nLeaf - remK else rankX)
      pure ((u + 1, remK - 1), (rankAcc + ch, rankX'))
    else
      pure ((u + 1, remK), (rankAcc, rankX))

private theorem rankCombination_drop_split {bs : List Bool} {u : ℕ} (hu : u < bs.length) :
    (bs.drop u).count true = (if bs[u] then 1 else 0) + (bs.drop (u + 1)).count true ∧
    Cslib.BitString.rankCombination (bs.drop u) =
      (if bs[u] then (bs.length - 1 - u).choose ((bs.drop u).count true) else 0) +
        Cslib.BitString.rankCombination (bs.drop (u + 1)) := by
  rw [← List.getElem_cons_drop hu]
  cases hbu : bs[u]
  · simp [Cslib.BitString.rankCombination]
  · have hlen : (bs.drop (u + 1)).length = bs.length - 1 - u := by
      simp
      omega
    simp [Cslib.BitString.rankCombination, hlen]
    omega

private theorem count_true_take_ofFn {m : ℕ} (S : Finset (Fin m)) {u : ℕ} (hu : u ≤ m) :
    ((List.ofFn fun i : Fin m => decide (i ∈ S)).take u).count true =
      (S.filter fun i : Fin m => i.val < u).card := by
  set bs := List.ofFn fun i : Fin m => decide (i ∈ S)
  have hcnt : (bs.take u).count true =
      ((Finset.range u).filter fun j => bs.getD j false = true).card := by
    induction u with
    | zero => simp
    | succ u ih =>
      have hlen : bs.length = m := List.length_ofFn
      have h1 : bs.take (u + 1) = bs.take u ++ [bs[u]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
        rfl
      rw [h1, List.count_append, ih (by omega), Finset.range_add_one, Finset.filter_insert]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : u < bs.length),
        Option.getD_some]
      cases bs[u]'(by omega)
      · simp
      · simp [Finset.card_insert_of_notMem]
  rw [hcnt]
  refine Finset.card_bij (fun j hj => ⟨j, (mem_range.mp (mem_filter.mp hj).1).trans_le hu⟩)
    (fun j hj => by
      have hjr := mem_range.mp (mem_filter.mp hj).1
      have hjT := (mem_filter.mp hj).2
      have hlt : j < bs.length := by
        simp [bs]
        omega
      simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_ofFn, decide_eq_true_eq] at hjT
      exact mem_filter.mpr ⟨hjT, hjr⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun x hx => by
      obtain ⟨hxS, hxu⟩ := mem_filter.mp hx
      refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr hxu, ?_⟩, rfl⟩
      have hlt : x.val < bs.length := by simp [bs]
      simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_ofFn, decide_eq_true_eq]
      exact hxS)

private theorem rankCombination_drop_le (u : ℕ) (bs : List Bool) :
    Cslib.BitString.rankCombination (bs.drop u) ≤ Cslib.BitString.rankCombination bs := by
  induction u generalizing bs with
  | zero => simp
  | succ k ih =>
    cases bs with
    | nil => simp
    | cons b xs =>
      have hk := ih xs
      cases b <;> simp [Cslib.BitString.rankCombination] at * <;> omega

private def RankActStepPre (w : ℕ) : (MinimapBaseSubEnv × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) →
    Memory.State → Prop
  | ((env, xNew), ((u, remK), (rankAcc, rankX))), s =>
    ∃ (X : ℕ) (S' : { S : Finset (Fin env.mm.uLeaf) // S.card = env.mm.nLeaf }),
      let bs := List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)
      env.mm.w = w ∧ env.Valid X s.frontier ∧
      ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem ∧
      (∀ i : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + i.val) 1 env.mm.w s.mem =
          if i ∈ S'.val then 1 else 0) ∧
      xNew < env.mm.uLeaf ∧ u < env.mm.uLeaf ∧
      remK = (bs.drop u).count true ∧
      rankAcc + Cslib.BitString.rankCombination (bs.drop u) < env.chooseUn ∧
      rankX < env.mm.nLeaf

private theorem realizes_rankActStep :
    Realizes .exact rankActStepProg WordEncoding.encode WordEncoding.encode
      RankActStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, xNew⟩, ⟨⟨u, remK⟩, ⟨rankAcc, rankX⟩⟩⟩
    obtain ⟨X, S', hew, hv, hch, hact, hx, hu, hrk, hrc, hrx⟩ := h
    subst hew
    set bs := List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)
    have hlen : bs.length = env.mm.uLeaf := List.length_ofFn
    have hcnt : bs.count true = env.mm.nLeaf := by
      simpa [bs] using Cslib.BitString.count_true_ofFn_decide_mem S'.property
    have hremK_le : remK ≤ env.mm.nLeaf := by
      have hsp := congrArg (List.count true) (List.take_append_drop u bs)
      rw [List.count_append] at hsp
      omega
    have hact_end := base_act_entry_lt env (hu.trans_le (Nat.le_add_right _ _))
    have hch_end := base_choose_entry_lt hv (by omega : env.mm.uLeaf - 1 - u < env.mm.uLeaf + 1)
      (by omega : remK < env.mm.nLeaf + 1)
    have hmul_sub := Nat.le_mul_of_pos_right
      ((env.mm.uLeaf - 1 - u) * (env.mm.nLeaf + 1) + remK) hv.toInitValid.subBits_pos
    have hmul_n := Nat.le_mul_of_pos_right (env.mm.uLeaf - 1 - u) (Nat.zero_lt_succ env.mm.nLeaf)
    have ⟨hdc, hdrop⟩ := rankCombination_drop_split (bs := bs) (u := u) (by omega)
    have := hv.toInitValid.two_mul_nLeaf_le_uLeaf
    have := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv.uLeaf_add_nLeaf_lt_pow
    have := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hv.uLeaf_add_nLeaf_lt_pow
    have := hv.toInitValid.chooseUn_lt_pow_w
    have := hv.toInitValid.subBits_pos
    have := hv.subBits_le_w
    have := hv.six_le_w
    have := hv.nLeaf_pos
    have := hv.baseEndBit_fits
    have := Nat.lt_two_pow_self (n := env.mm.w)
    try rw [clientState_readBitsAtGenProg] at *
    try simp only [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
      MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.actOff] at *
    have hu' : u < env.scan.elem.base.ctx.env.uLeaf := hu
    have hc_val := hch.choose_eq (env.scan.elem.base.ctx.env.uLeaf - 1 - u)
      (by omega) remK hremK_le
    have hrc_mono := rankCombination_drop_le u bs
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, by omega, hact_end, hv.baseFrontier_le⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, hv.subBits_le_w, hch_end, hv.baseFrontier_le⟩
      | exact hact_end.trans hv.baseEndBit_fits
      | exact hch_end.trans hv.baseEndBit_fits
      | omega
      | (cases hbu : bs[u]'(by omega)
         · have hnm : (⟨u, hu⟩ : Fin env.mm.uLeaf) ∉ S'.val := by simpa [bs] using hbu
           exact absurd (hc.symm.trans ((hact ⟨u, hu⟩).trans (ite_eq_right hnm))) (by decide)
         · simp only [hbu, ↓reduceIte, hlen] at hdrop hdc
           rw [← hrk] at hdrop hdc
           dsimp only [MinimapBaseSubEnv.mm] at hdrop
           rw [hdrop] at hrc
           have hm' : (⟨u, hu⟩ : Fin env.scan.elem.base.ctx.env.uLeaf) ∈ S'.val := by
             simpa [bs] using hbu
           rw [(hact ⟨u, hu⟩).trans (ite_eq_left hm')] at *
           rw [hc_val] at *
           omega)

private def rankActLoopProg :
    ((MinimapBaseSubEnv × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | ((en, st₀), fuel) => iterate rankActStepProg en fuel st₀

private theorem realizes_rankActLoop :
    Realizes .exact rankActLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((en, st₀), fuel) s =>
        iterationSafe rankActStepProg RankActStepPre w en fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_rankActStep
    fun _ _ => by prog_cost [rankActStepProg, memoryCost_readBitsAtGenProg]

private theorem rankActStepProg_ft {X u remK rankAcc rankX : ℕ} {env : MinimapBaseSubEnv}
    {S' : { S : Finset (Fin env.mm.uLeaf) // S.card = env.mm.nLeaf }}
    {xNew : Fin env.mm.uLeaf} {hxNew : xNew ∈ S'.val} {s : Memory.State}
    (hv : env.Valid X s.frontier)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (hact : ∀ i : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + i.val) 1 env.mm.w s.mem =
        if i ∈ S'.val then 1 else 0)
    (hu : u < env.mm.uLeaf)
    (hrk : remK = ((List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)).drop u).count true)
    (hra : rankAcc = Cslib.BitString.rankCombination
        (List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)) -
      Cslib.BitString.rankCombination
        ((List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)).drop u))
    (hrx : xNew.val < u → rankX = ((S'.val.orderIsoOfFin S'.property).symm ⟨xNew, hxNew⟩).val)
    (hrx_lt : rankX < env.mm.nLeaf) :
    let bs := List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)
    Memory.FramedTriple env.mm.w s
      (rankActStepProg ((env, xNew.val), ((u, remK), (rankAcc, rankX)))) 4 ∅
      fun res s' =>
      s' = s ∧ res.1.1 = u + 1 ∧ res.1.2 = (bs.drop (u + 1)).count true ∧
      res.2.1 = Cslib.BitString.rankCombination bs -
        Cslib.BitString.rankCombination (bs.drop (u + 1)) ∧
      (xNew.val < u + 1 →
        res.2.2 = ((S'.val.orderIsoOfFin S'.property).symm ⟨xNew, hxNew⟩).val) ∧
      res.2.2 < env.mm.nLeaf := by
  intro bs
  have hlen : bs.length = env.mm.uLeaf := List.length_ofFn
  have hcnt : bs.count true = env.mm.nLeaf := by
    simpa [bs] using Cslib.BitString.count_true_ofFn_decide_mem S'.property
  have htd : (bs.take u).count true + remK = env.mm.nLeaf := by
    have hsp := congrArg (List.count true) (List.take_append_drop u bs)
    rwa [List.count_append, hcnt, ← (hrk : remK = (bs.drop u).count true)] at hsp
  have hra' : rankAcc =
      Cslib.BitString.rankCombination bs - Cslib.BitString.rankCombination (bs.drop u) := hra
  have hremK_le : remK ≤ env.mm.nLeaf := by omega
  have ⟨hdc, hdrop⟩ := rankCombination_drop_split (bs := bs) (u := u) (by omega)
  have hrc := (base_read_ft hv (base_choose_entry_lt hv (by omega) (by omega))
    (width := env.rep.subBits)).mono le_rfl fun _ _ h =>
    And.intro (h.1.trans (hch.choose_eq (env.mm.uLeaf - 1 - u) (by omega) remK hremK_le)) h.2
  have hact_bd := base_act_entry_lt env (hu.trans_le (Nat.le_add_right _ _))
  have hrc_mono := rankCombination_drop_le u bs
  have hrc_mono' := rankCombination_drop_le (u + 1) bs
  unfold rankActStepProg
  by_cases huS : (⟨u, hu⟩ : Fin env.mm.uLeaf) ∈ S'.val
  · have hbu : bs[u]'(by omega) = true := by simp [bs, huS]
    simp only [hbu, ↓reduceIte] at hdc hdrop
    rw [hlen, ← (hrk : remK = (bs.drop u).count true)] at hdrop
    rw [← (hrk : remK = (bs.drop u).count true)] at hdc
    have hrb1 := (base_read_ft hv hact_bd (width := 1)).mono le_rfl fun _ _ h =>
      And.intro (h.1.trans ((hact ⟨u, hu⟩).trans (ite_eq_left huS))) h.2
    framed_triple [hrb1, hrc]
    dsimp only
    have htake_cnt : env.mm.nLeaf - remK = (S'.val.filter fun i => i.val < u).card := by
      rw [count_true_take_ofFn S'.val (by omega : u ≤ env.mm.uLeaf)] at htd
      omega
    refine ⟨rfl, rfl, by omega, by omega, fun hxu => ?_, ?_⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hxu) with heq | hlt
      · let e := S'.val.orderIsoOfFin S'.property
        have hcard : (S'.val.filter fun i => i.val < u).card = (e.symm ⟨xNew, hxNew⟩).val := by
          rw [← Fin.card_Iio (e.symm ⟨xNew, hxNew⟩)]
          refine Finset.card_bij (fun i hi => e.symm ⟨i, (Finset.mem_filter.mp hi).1⟩)
            (fun i hi => Finset.mem_Iio.mpr (e.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr
              (Fin.lt_def.mpr ((Finset.mem_filter.mp hi).2.trans_eq heq.symm)))))
            (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h))
            (fun j hj => ⟨(e j).val, Finset.mem_filter.mpr ⟨(e j).property,
              heq ▸ Fin.lt_def.mp (Subtype.coe_lt_coe.mpr (e.apply_symm_apply ⟨xNew, hxNew⟩ ▸
                e.lt_iff_lt.mpr (Finset.mem_Iio.mp hj)))⟩, e.symm_apply_apply j⟩)
        rw [ite_eq_left heq.symm, htake_cnt, hcard]
      · rw [ite_eq_right (by omega)]
        exact hrx hlt
    · by_cases hx : xNew.val = u
      · rw [ite_eq_left hx.symm, htake_cnt]
        exact lt_of_lt_of_eq (Finset.card_lt_card ⟨Finset.filter_subset _ _,
          fun h => (Finset.mem_filter.mp (h huS)).2.false⟩) S'.property
      · rw [ite_eq_right (Ne.symm hx)]
        exact hrx_lt
  · have hbu : bs[u]'(by omega) = false := by simp [bs, huS]
    simp only [hbu, Bool.false_eq_true, ↓reduceIte, zero_add] at hdrop hdc
    rw [← (hrk : remK = (bs.drop u).count true)] at hdc
    have hrb0 := (base_read_ft hv hact_bd (width := 1)).mono le_rfl fun _ _ h =>
      And.intro (h.1.trans ((hact ⟨u, hu⟩).trans (ite_eq_right huS))) h.2
    framed_triple [hrb0]
    dsimp only
    exact ⟨rfl, rfl, by omega, by omega, fun hxu => hrx (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hxu)
      fun heq => huS ((Fin.ext heq : xNew = ⟨u, hu⟩) ▸ hxNew)), hrx_lt⟩

private theorem rankActLoopProg_ft {X : ℕ} {env : MinimapBaseSubEnv}
    {S' : { S : Finset (Fin env.mm.uLeaf) // S.card = env.mm.nLeaf }}
    {xNew : Fin env.mm.uLeaf} {hxNew : xNew ∈ S'.val} {s : Memory.State}
    (hv : env.Valid X s.frontier)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (hact : ∀ i : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + i.val) 1 env.mm.w s.mem =
        if i ∈ S'.val then 1 else 0) :
    iterationSafe rankActStepProg RankActStepPre env.mm.w (env, xNew.val)
      env.mm.uLeaf ((0, env.mm.nLeaf), (0, 0)) s ∧
    Memory.FramedTriple env.mm.w s
      (rankActLoopProg (((env, xNew.val), ((0, env.mm.nLeaf), (0, 0))), env.mm.uLeaf))
      (4 * env.mm.uLeaf) ∅ fun res s' =>
      s' = s ∧ res.2.1 = (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf S').val ∧
      res.2.2 = ((S'.val.orderIsoOfFin S'.property).symm ⟨xNew, hxNew⟩).val := by
  set bs := List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)
  have hlen : bs.length = env.mm.uLeaf := List.length_ofFn
  have hcnt : bs.count true = env.mm.nLeaf := by
    simpa [bs] using Cslib.BitString.count_true_ofFn_decide_mem S'.property
  have hrb_lt : Cslib.BitString.rankCombination bs < env.chooseUn := by
    have h1 := Cslib.BitString.rankCombination_lt_choose bs
    rw [hlen, hcnt, ← hv.chooseUn_eq] at h1
    exact h1
  dsimp only [rankActLoopProg]
  refine Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := rankActStepProg)
    (safe := RankActStepPre) (d := (env, xNew.val)) (n := env.mm.uLeaf)
    (a₀ := ((0, env.mm.nLeaf), (0, 0))) (c := 4) (S := ∅)
    (fun k r t => t = s ∧ r.1.1 = k ∧ r.1.2 = (bs.drop k).count true ∧
      r.2.1 = Cslib.BitString.rankCombination bs -
        Cslib.BitString.rankCombination (bs.drop k) ∧
      (xNew.val < k → r.2.2 = ((S'.val.orderIsoOfFin S'.property).symm ⟨xNew, hxNew⟩).val) ∧
      r.2.2 < env.mm.nLeaf)
    ⟨rfl, rfl, by simp [hcnt], by simp, fun h => absurd h (Nat.not_lt_zero _), hv.nLeaf_pos⟩
    (fun k hk ⟨⟨u, remK⟩, ⟨rankAcc, rankX⟩⟩ t ⟨ht, hu, hrk, hra, hrx, hrxl⟩ _ => by
      subst ht hu
      have hmono := rankCombination_drop_le u bs
      have hra_lt : rankAcc + Cslib.BitString.rankCombination (bs.drop u) < env.chooseUn := by
        dsimp only at hra hmono hrb_lt
        dsimp only [bs] at *
        omega
      refine ⟨⟨X, S', rfl, hv, hch, hact, xNew.isLt, hk, hrk, hra_lt, hrxl⟩,
        rankActStepProg_ft hv hch hact hk hrk hra hrx hrxl⟩)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ t ⟨ht, _, _, hra, hrx, _⟩ _ => by
      subst ht
      have hdrop : bs.drop env.mm.uLeaf = [] := List.drop_of_length_le (by omega)
      rw [hdrop, Cslib.BitString.rankCombination, Nat.sub_zero] at hra
      exact ⟨rfl, hra.trans (Cslib.BitString.val_subsetEquiv S').symm, hrx xNew.isLt⟩)

/-- Replacing one element `orderEmbOfFin hS rOld` by an outside element `xNew` preserves `S.card`.
-/
theorem sPrime_card_eq {U' n' : ℕ} {S : Finset (Fin U')} (hS : S.card = n')
    (rOld : Fin n') {xNew : Fin U'}
    (hx : xNew ∉ S.erase (S.orderEmbOfFin hS rOld)) :
    (insert xNew (S.erase (S.orderEmbOfFin hS rOld))).card = n' := by
  have hxOld := S.orderEmbOfFin_mem hS rOld
  rw [card_insert_of_notMem hx, card_erase_of_mem hxOld, hS]
  have := rOld.isLt
  omega

/-- Parameter-free Word-RAM program populating active-item bitmask `act` for `S' = (S \ {xOld}) ∪
{xNew}` and returning `(rank(S'), rank_{S'}(xNew))`. -/
def setupSPrimeActProg : (MinimapBaseSubEnv × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((env, subIdx), (xOld, xNew)) => do
    let _ ← clearActOnlyLoopProg ((env, 0), env.mm.uLeaf)
    setActBinsProg env.scan
    setActBallsProg (env.scan, subIdx)
    writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xOld, 1, env.mm.w⟩, 0)
    writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xNew, 1, env.mm.w⟩, 1)
    let rk ← rankActLoopProg (((env, xNew), ((0, env.mm.nLeaf), (0, 0))), env.mm.uLeaf)
    pure rk.2

/-- Safety precondition for `setupSPrimeActProg` at machine word width `w`. -/
@[expose] def SetupSPrimeActPre (w : ℕ) : (MinimapBaseSubEnv × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((env, subIdx), (xOld, xNew)), s =>
    ∃ (X rOld : ℕ) (hsub : subIdx < env.chooseUn) (hro : rOld < env.mm.nLeaf)
      (hx : xNew < env.mm.uLeaf) (hv : env.Valid X s.frontier),
      env.mm.w = w ∧ Memory.WellFormed w s ∧
      ElemTabRep env.scan.elem s.mem ∧
      ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem ∧
      let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xOld = (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩).val ∧
      (⟨xNew, hx⟩ : Fin env.mm.uLeaf) ∉ S.val.erase (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩)

private theorem elem_preserve_act_disj {X fr : ℕ} {env : MinimapBaseSubEnv} {s t : Memory.State}
    (hv : env.Valid X fr) (helem : ElemTabRep env.scan.elem s.mem)
    (hdisj : ∀ off width,
      (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem := fun sj r => by
  have hsi : sj.val < env.scan.elem.base.chooseUn := by
    rw [hv.chooseUn_eq]
    exact sj.isLt
  obtain ⟨hlo, hhi, hend⟩ := env.scan.elem.elemEntry_bounds hsi r.isLt
  have h1e := hv.elem_act_disjoint
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  exact (hdisj _ _ (by wram_omega)).trans (helem sj r)

private theorem setupSPrime_baseAct_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem) :
    let prog := do
      let _ ← clearActOnlyLoopProg ((env, 0), env.mm.uLeaf)
      setActBinsProg env.scan
      setActBallsProg (env.scan, subIdx)
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    Memory.FramedTriple env.mm.w s prog
      (4 * env.mm.uLeaf + 4 * env.mm.nLeaf + 6 * env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
          if u ∈ S.val then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s'.mem = 1) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro prog si S
  have hscan_reg : env.scan.writeRegion ⊆ env.writeRegion := Set.Ico_subset_Ico_right
    (Nat.add_le_add_left (BitPackedArray.packedWords_mono
      (le_max_left env.scan.writeEndBit env.bufEndBit) le_rfl) _)
  obtain ⟨_, t1, _, _, hft1, _, hwf1, hfr1, hu1, hd1⟩ :=
    (clearActOnlyLoopProg_ft hv hwf).2.exists_eq
  have hv1 : env.Valid X t1.frontier := hfr1.symm ▸ hv
  obtain ⟨_, t2, _, _, hft2, _, hwf2, hfr2, hb2, hd2⟩ :=
    ((setActBinsProg_ft hv1.toScanValid hwf1).weaken hscan_reg fun _ _ h _ => h).exists_eq
  have hv2 : env.Valid X t2.frontier := hfr2.symm ▸ hv1
  have hu2 : ∀ u < env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u) 1 env.mm.w t2.mem = 0 := fun u hu => by
    dsimp only [MinimapBaseSubEnv.mm] at *
    exact (hd2 _ _ (Or.inl (by wram_omega))).trans (hu1 u hu)
  have helem2 := elem_preserve_act_disj (t := t2) hv helem fun o w hd =>
    (hd2 o w (hd.elim (fun h => Or.inl (h.trans (Nat.le_add_right _ _))) Or.inr)).trans
      (hd1 o w (hd.elim Or.inl (fun h => Or.inr (by
        dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.actOff,
          MinimapScanEnv.actEndBit] at h ⊢
        omega))))
  obtain ⟨_, t3, _, _, hft3, _, hwf3, hfr3, ha3, hd3⟩ :=
    ((setActBallsProg_ft hv2.toScanValid hwf2 hsub helem2 hu2).weaken
      hscan_reg fun _ _ h _ => h).exists_eq
  unfold prog
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hft1 hft2 hft3 ⊢
  framed_walk
  refine ⟨hwf3, hfr3.trans (hfr2.trans hfr1), ha3, fun b => by
      dsimp only [MinimapBaseSubEnv.mm] at *
      exact (hd3 _ _ (Or.inr (by wram_omega))).trans (hb2 b.val b.isLt),
    fun o w hdw => by
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
      have ha_d : o + w ≤ env.actOff ∨ env.actOff + env.scan.elem.base.ctx.env.uLeaf ≤ o := by
        wram_omega
      exact (hd3 o w ha_d).trans ((hd2 o w (by wram_omega)).trans (hd1 o w ha_d))⟩

private theorem setupSPrime_writeAct_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) :
    let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
    let xOld := S.val.orderEmbOfFin S.property rOld
    let S' : { T : Finset (Fin env.mm.uLeaf) // T.card = env.mm.nLeaf } :=
      ⟨insert xNew (S.val.erase xOld), sPrime_card_eq S.property rOld hxNew⟩
    let prog := do
      let _ ← clearActOnlyLoopProg ((env, 0), env.mm.uLeaf)
      setActBinsProg env.scan
      setActBallsProg (env.scan, subIdx)
      writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xOld.val, 1, env.mm.w⟩, 0)
      writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xNew.val, 1, env.mm.w⟩, 1)
    Memory.FramedTriple env.mm.w s prog (4 * env.mm.uLeaf + 10 * env.mm.nLeaf + 8)
      env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
          if u ∈ S'.val then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s'.mem = 1) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro S xOld S' prog
  obtain ⟨_, t3, _, _, hft3, _, hwf3, hfr3, ha3, hb3, hd3⟩ :=
    (setupSPrime_baseAct_ft hv hwf hsub helem).exists_eq
  have hv3 : env.Valid X t3.frontier := hfr3.symm ▸ hv
  have h1w : 1 ≤ env.mm.w := Nat.le_trans (by decide) hv.six_le_w
  have hs4 := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwf3 h1w
    (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.succ_le_of_lt xOld.isLt) env.actOff)
    (val := 0)
  have hwr4 := base_write_ft hv3 hwf3 h1w
    (base_act_entry_lt_writeEnd env (xOld.isLt.trans_le (Nat.le_add_right _ _)))
    (bitPos := env.actOff + xOld.val) (width := 1) (val := 0)
  let t4 : Memory.State :=
    { mem := writeBitsAt env.mm.streamBase (env.actOff + xOld.val) 1 env.mm.w t3.mem 0,
      frontier := t3.frontier }
  have hs5 := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hs4.1 h1w
    (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.succ_le_of_lt xNew.isLt) env.actOff)
    (val := 1) (s := t4)
  have hwr5 := base_write_ft hv3 hs4.1 h1w
    (base_act_entry_lt_writeEnd env (xNew.isLt.trans_le (Nat.le_add_right _ _)))
    (s := t4) (bitPos := env.actOff + xNew.val) (width := 1) (val := 1)
  have hprog_eq : prog = (do
      let _ ← (do
        let _ ← clearActOnlyLoopProg ((env, 0), env.mm.uLeaf)
        setActBinsProg env.scan
        setActBallsProg (env.scan, subIdx))
      writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xOld.val, 1, env.mm.w⟩, 0)
      writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xNew.val, 1, env.mm.w⟩, 1)) := by
    simp only [prog, bind_assoc]
  rw [hprog_eq]
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hft3 hwr4 hwr5 ⊢
  framed_walk
  refine ⟨hs5.1, hfr3, fun u => ?_, fun b => by
      dsimp only [t4] at hs5 ⊢
      exact (hs5.2.2.2.2 _ _ (Or.inr (Nat.le_add_right _ _))).trans
        ((hs4.2.2.2.2 _ _ (Or.inr (Nat.le_add_right _ _))).trans (hb3 b)),
    fun off wid hd => by
      have ha_d : off + wid ≤ env.actOff ∨ env.actOff + env.mm.uLeaf ≤ off := hd.imp id fun h => by
        dsimp only [MinimapBaseSubEnv.mm] at h ⊢
        wram_omega
      exact (hs5.2.2.2.2 _ _ ha_d).trans ((hs4.2.2.2.2 _ _ ha_d).trans (hd3 _ _ hd))⟩
  dsimp only [t4] at hs5 ⊢
  by_cases hxn : u = xNew
  · subst hxn
    rw [ite_eq_left (mem_insert_self _ _)]
    exact hs5.2.2.1 (by decide)
  · rw [hs5.2.2.2.1 _ _ (Nat.lt_or_gt_of_ne fun h => hxn (Fin.ext (Nat.add_left_cancel h)))]
    by_cases hxo : u = xOld
    · subst hxo
      rw [ite_eq_right (by simp [S', hxn])]
      exact hs4.2.2.1 (by decide)
    · rw [hs4.2.2.2.1 _ _ (Nat.lt_or_gt_of_ne fun h => hxo (Fin.ext (Nat.add_left_cancel h))),
        ha3 u]
      have heq : u ∈ S'.val ↔ u ∈ S.val := by
        simp only [S', mem_insert, mem_erase, hxn, hxo, false_or, ne_eq,
          not_false_eq_true, true_and]
      dsimp only [S] at heq ⊢
      simp only [heq]

private theorem chooseTabRep_congr_act {X fr : ℕ} {env : MinimapBaseSubEnv} {s t : Memory.State}
    (hv : env.Valid X fr) (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (hd : ∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff t.mem :=
  ⟨fun m hm j hj => by
    have hmul := StrideOmega.mul_add_le_of_lt (s := env.rep.subBits)
      (mul_add_lt_mul_bound (by omega : m < env.mm.uLeaf + 1) (by omega : j < env.mm.nLeaf + 1))
    have := hv.choose_act_disjoint
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    exact (hd _ _ (by wram_omega)).trans (hch.choose_eq m hm j hj)⟩

/-- `Memory.FramedTriple` specification for `setupSPrimeActProg`, populating `act` for `S'`,
preserving slices outside `act`, and returning `(rank(S'), rank_{S'}(xNew))` within
`8 * uLeaf + 10 * nLeaf + 8` cost and `env.writeRegion`. -/
theorem setupSPrimeActProg_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) :
    let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
    let xOld := S.val.orderEmbOfFin S.property rOld
    let S' : { T : Finset (Fin env.mm.uLeaf) // T.card = env.mm.nLeaf } :=
      ⟨insert xNew (S.val.erase xOld), sPrime_card_eq S.property rOld hxNew⟩
    Memory.FramedTriple env.mm.w s (setupSPrimeActProg ((env, subIdx), (xOld.val, xNew.val)))
      (8 * env.mm.uLeaf + 10 * env.mm.nLeaf + 8) env.writeRegion fun res s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      res.1 = (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf S').val ∧
      res.2 = ((S'.val.orderIsoOfFin S'.property).symm ⟨xNew, mem_insert_self _ _⟩).val ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
          if u ∈ S'.val then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s'.mem = 1) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro S xOld S'
  obtain ⟨_, t5, _, _, hft5, _, hwf5, hfr5, ha5, hb5, hd5⟩ :=
    (setupSPrime_writeAct_ft hv hwf hsub helem hxNew).exists_eq
  have hv5 : env.Valid X t5.frontier := hfr5.symm ▸ hv
  have hch5 := chooseTabRep_congr_act hv5 hch hd5
  obtain ⟨rk, t6, _, _, hft6, _, ht6, hr1, hr2⟩ :=
    (rankActLoopProg_ft (hxNew := mem_insert_self _ _) hv5 hch5 ha5).2.exists_eq
  have hprog_eq : setupSPrimeActProg ((env, subIdx), (xOld.val, xNew.val)) = (do
      let _ ← (do
        let _ ← clearActOnlyLoopProg ((env, 0), env.mm.uLeaf)
        setActBinsProg env.scan
        setActBallsProg (env.scan, subIdx)
        writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xOld.val, 1, env.mm.w⟩, 0)
        writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xNew.val, 1, env.mm.w⟩, 1))
      let rk ← rankActLoopProg (((env, xNew.val), ((0, env.mm.nLeaf), (0, 0))), env.mm.uLeaf)
      pure rk.2) := by
    simp only [setupSPrimeActProg, bind_assoc]
  rw [hprog_eq]
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hft5 hft6 ⊢
  framed_walk
  subst ht6
  exact ⟨hwf5, hfr5, hr1, hr2, ha5, hb5, hd5⟩

private theorem setupSPrimeAct_balls_safe {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem) :
    let t1 := (Memory.spec 0).clientState s (clearActOnlyLoopProg ((env, 0), env.mm.uLeaf))
    let t2 := (Memory.spec 0).clientState t1 (setActBinsProg env.scan)
    SetActBallsPre env.mm.w (env.scan, subIdx) t2 := by
  have hc := clearActOnlyLoopProg_ft hv hwf
  obtain ⟨_, _, _, hwf1, hfr1, hu1, hd1⟩ := framedTriple_iff_realization.mp hc.2
  have hb := setActBinsProg_ft (hfr1.symm ▸ hv.toScanValid) hwf1
  obtain ⟨_, _, _, hwf2, hfr2, _, hd2⟩ := framedTriple_iff_realization.mp hb
  have he2 : ElemTabRep env.scan.elem _ :=
    elem_preserve_act_disj (t := (Memory.spec 0).clientState _ (setActBinsProg env.scan))
      hv helem fun o w hd =>
      (hd2 o w (hd.elim (fun h => Or.inl (h.trans (Nat.le_add_right _ _))) Or.inr)).trans
        (hd1 o w (hd.elim Or.inl (fun h => Or.inr (by
          dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.actOff,
            MinimapScanEnv.actEndBit] at h ⊢
          omega))))
  have ha2 : ∀ u < env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u) 1 env.mm.w _ = 0 :=
    fun u hu => by
      dsimp only [MinimapBaseSubEnv.mm] at *
      exact (hd2 _ _ (Or.inl (by wram_omega))).trans (hu1 u hu)
  exact ⟨X, rfl, hfr2.symm ▸ hfr1.symm ▸ hv.toScanValid, hwf2, hsub, he2, ha2⟩

/-- Uniform `Realizes .exact` certificate for `setupSPrimeActProg`. -/
theorem realizes_setupSPrimeAct :
    Realizes .exact setupSPrimeActProg WordEncoding.encode WordEncoding.encode
      SetupSPrimeActPre (fun _ _ => 0) := by
  realize [realizes_clearActOnlyLoop, realizes_setActBins, realizes_setActBalls,
    realizes_writeBitsAtGen, realizes_rankActLoop]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, subIdx⟩, ⟨xOld, xNew⟩⟩
    obtain ⟨X, rOld, hsub, hro, hx, hv, hew, hwf, helem, hch, hxo, hxNew⟩ := h
    subst hew
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    have hxo_lt : xOld < env.mm.uLeaf := hxo ▸ (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩).isLt
    have hc := clearActOnlyLoopProg_ft hv hwf
    obtain ⟨_, _, _, hwf1, hfr1, _, _⟩ := framedTriple_iff_realization.mp hc.2
    have hwa := setupSPrime_writeAct_ft (rOld := ⟨rOld, hro⟩) hv hwf hsub helem hxNew
    obtain ⟨_, _, _, _, hfr5, ha5, _, hd5⟩ := framedTriple_iff_realization.mp hwa
    have hch5 := chooseTabRep_congr_act (hfr5.symm ▸ hv) hch hd5
    have hrk := rankActLoopProg_ft (hxNew := mem_insert_self _ _) (hfr5.symm ▸ hv) hch5 ha5
    have h1w : 1 ≤ env.mm.w := Nat.le_trans (by decide) hv.six_le_w
    have hfr3 : ((Memory.spec 0).clientState ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (clearActOnlyLoopProg ((env, 0), env.mm.uLeaf)))
        (setActBinsProg env.scan)) (setActBallsProg (env.scan, subIdx))).frontier = s.frontier := by
      have h := (framedTriple_iff_realization.mp
        (setupSPrime_baseAct_ft hv hwf hsub helem)).2.2.2.2.1
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind] at h
      exact h
    have hrk1 := hrk.1
    obtain ⟨_, _, _, _, _, hrk_v2⟩ := framedTriple_iff_realization.mp hrk.2
    simp only [← hxo] at hrk1 hrk_v2
    repeat rw [StateTransitionSpec.clientState_bind] at hrk1 hrk_v2
    repeat rw [clientState_writeBitsAtGenProg] at *
    have hfr_we := base_frontier_writeEnd hv
    have hxo_we := base_act_entry_lt_writeEnd env (hxo_lt.trans_le (Nat.le_add_right _ _))
    have hxo_fits := (hxo_we.trans_le (base_writeEnd_le_endBit env)).trans hv.baseEndBit_fits
    have hxn_we := base_act_entry_lt_writeEnd env (hx.trans_le (Nat.le_add_right _ _))
    have hxn_fits := (hxn_we.trans_le (base_writeEnd_le_endBit env)).trans hv.baseEndBit_fits
    have := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv.uLeaf_add_nLeaf_lt_pow
    have := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hv.uLeaf_add_nLeaf_lt_pow
    have := hv.toInitValid.chooseUn_lt_pow_w
    have := hv.nLeaf_pos
    have := hv.baseEndBit_fits
    have := Nat.lt_two_pow_self (n := env.mm.w)
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
      MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.actOff] at *
    rw [hfr3] at hrk1 hrk_v2
    try rw [hfr3]
    first
      | exact hc.1
      | exact ⟨X, rfl, hfr1.symm ▸ hv.toScanValid, hwf1⟩
      | exact setupSPrimeAct_balls_safe hv hwf hsub helem
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, h1w, hxo_we, hfr_we⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, h1w, hxn_we, hfr_we⟩
      | exact hxo_fits
      | exact hxn_fits
      | exact hrk1
      | omega

/-- Bijection (`Equiv`) from `Fin n'` onto `S' = (S \ {xOld}) ∪ {xNew}` placing `xNew` at index
`rOld`. -/
noncomputable def sPrimeElemEquiv {U' n' : ℕ}
    (S : { T : Finset (Fin U') // T.card = n' }) (rOld : Fin n') {xNew : Fin U'}
    (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) :
    Fin n' ≃ ↥(insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))) :=
  let xOld := S.val.orderEmbOfFin S.property rOld
  let S' := insert xNew (S.val.erase xOld)
  let f : Fin n' → ↥S' := fun r =>
    if h : r = rOld then ⟨xNew, mem_insert_self _ _⟩
    else ⟨S.val.orderEmbOfFin S.property r, mem_insert_of_mem (mem_erase.mpr
      ⟨fun heq => h ((S.val.orderEmbOfFin S.property).injective heq),
        S.val.orderEmbOfFin_mem S.property r⟩)⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun r₁ r₂ heq => by
    have hval : (f r₁).val = (f r₂).val := congrArg Subtype.val heq
    by_cases h1 : r₁ = rOld <;> by_cases h2 : r₂ = rOld
    · exact h1.trans h2.symm
    · exfalso
      simp only [f, h1, ↓reduceDIte, h2] at hval
      exact hxNew (hval ▸ mem_erase.mpr
        ⟨fun h => h2 ((S.val.orderEmbOfFin S.property).injective h),
          S.val.orderEmbOfFin_mem S.property r₂⟩)
    · exfalso
      simp only [f, h1, ↓reduceDIte, h2] at hval
      exact hxNew (hval.symm ▸ mem_erase.mpr
        ⟨fun h => h1 ((S.val.orderEmbOfFin S.property).injective h),
          S.val.orderEmbOfFin_mem S.property r₁⟩)
    · simp only [f, h1, ↓reduceDIte, h2] at hval
      exact (S.val.orderEmbOfFin S.property).injective hval,
    (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact (sPrime_card_eq S.property rOld hxNew).symm)⟩)

/-- Evaluates `(sPrimeElemEquiv S rOld hxNew r).val` as `xNew` at `r = rOld` and
`S.val.orderEmbOfFin S.property r` otherwise. -/
theorem sPrimeElemEquiv_apply_val {U' n' : ℕ}
    (S : { T : Finset (Fin U') // T.card = n' }) (rOld : Fin n') {xNew : Fin U'}
    (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) (r : Fin n') :
    (sPrimeElemEquiv S rOld hxNew r).val =
      if r = rOld then xNew else S.val.orderEmbOfFin S.property r := by
  dsimp only [sPrimeElemEquiv, Equiv.ofBijective_apply]
  split_ifs <;> rfl

/-! ### 3. Post-replacement single-round matching (`transMatchLoopProg`) -/

/-- Word-RAM step matching ball `r` of post-replacement subset `S'` in round `roundIdx`, writing
`1 + b` (or `0` if unmatched) into scratch buffer `buf[r]`. -/
def transMatchStepProg :
    ((((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((((env, subIdx), rOld), xNew), roundIdx), r) => do
    let a ← readTransElemProg ((((env, subIdx), rOld), xNew), r)
    let actA ← readBitsAtGenProg ⟨env.mm.streamBase, env.actOff + a, 1, env.mm.w⟩
    if actA = 1 then do
      let pa ← readBitsAtGenProg ⟨env.mm.streamBase,
        env.schemeOff + (roundIdx * (env.mm.uLeaf + env.mm.nLeaf) + a) * (env.idBits + 1),
        env.idBits + 1, env.mm.w⟩
      if pa < env.mm.uLeaf + env.mm.nLeaf then do
        let nextZ ← scanCircleNextProg (env.scan, roundIdx, pa)
        if env.mm.uLeaf ≤ nextZ ∧ nextZ < env.mm.uLeaf + env.mm.nLeaf then do
          writeBitsAtGenProg (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits,
            env.rep.slotBits, env.mm.w⟩, 1 + (nextZ - env.mm.uLeaf))
          pure (r + 1)
        else do
          writeBitsAtGenProg (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits,
            env.rep.slotBits, env.mm.w⟩, 0)
          pure (r + 1)
      else do
        writeBitsAtGenProg (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits,
          env.rep.slotBits, env.mm.w⟩, 0)
        pure (r + 1)
    else do
      writeBitsAtGenProg (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits,
        env.rep.slotBits, env.mm.w⟩, 0)
      pure (r + 1)

/-- Safety precondition for `transMatchStepProg` at machine word width `w`. -/
@[expose] def TransMatchStepPre (w : ℕ) :
    ((((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((((env, subIdx), _), xNew), roundIdx), r), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ subIdx < env.chooseUn ∧
      xNew < env.mm.uLeaf ∧ roundIdx < env.mm.uLeaf ∧ r < env.mm.nLeaf

private theorem realizes_transMatchStep :
    Realizes .exact transMatchStepProg WordEncoding.encode WordEncoding.encode
      TransMatchStepPre (fun _ _ => 0) := by
  realize [realizes_readTransElem, realizes_readBitsAtGen, realizes_scanCircleNext,
    realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨⟨⟨⟨env, subIdx⟩, rOld⟩, xNew⟩, roundIdx⟩, r⟩
    obtain ⟨X, hew, hv, hsub, hx, hrnd, hr⟩ := h
    subst hew
    have ha_lt := clientResult_readTransElem_lt (subIdx := subIdx) (rOld := rOld) (r := r) hv hx
    have hsb_w := base_slotBits_le_w hv
    have hbuf_lt := base_buf_entry_lt hv hr
    have hsc_lt := base_scheme_entry_lt env hrnd (ha_lt.trans_le (Nat.le_add_right _ _))
    have hfr_el : ((Memory.spec 0).clientState s
        (readTransElemProg ((((env, subIdx), rOld), xNew), r))).frontier = s.frontier :=
      congrArg Memory.State.frontier (clientState_readTransElem _ _)
    have hfr_we := base_frontier_writeEnd hv
    have hact_end := base_act_entry_lt env (ha_lt.trans_le (Nat.le_add_right _ _))
    have hact_fits := hact_end.trans hv.baseEndBit_fits
    have hsc_fits := hsc_lt.trans hv.baseEndBit_fits
    have hbuf_fits := (hbuf_lt.trans_le (base_writeEnd_le_endBit env)).trans hv.baseEndBit_fits
    have hpos_id : 0 < env.idBits + 1 := Nat.zero_lt_succ _
    have hmul_sc := Nat.le_mul_of_pos_right (roundIdx * (env.mm.uLeaf + env.mm.nLeaf) +
      (Memory.spec 0).clientResult s (readTransElemProg ((((env, subIdx), rOld), xNew), r)))
      hpos_id
    have hmul_ru := Nat.le_mul_of_pos_right roundIdx (by
      have := hv.nLeaf_pos
      omega : 0 < env.mm.uLeaf + env.mm.nLeaf)
    have hsb2 := hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos
    have hmul_buf := Nat.le_mul_of_pos_right r (Nat.lt_of_lt_of_le Nat.zero_lt_two hsb2)
    have := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv.uLeaf_add_nLeaf_lt_pow
    have := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hv.uLeaf_add_nLeaf_lt_pow
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := hv.toInitValid.chooseUn_lt_pow_w
    have := hv.idBits_succ_le_w
    have := hv.six_le_w
    have := hv.nLeaf_pos
    have := hv.baseEndBit_fits
    have := Nat.lt_two_pow_self (n := env.mm.w)
    have hlt_pow := hv.two_nLeaf_lt_slotBits.trans_le (Nat.pow_le_pow_right two_pos hsb_w)
    repeat
      first
        | rw [clientState_readBitsAtGenProg] at *
        | rw [clientState_scanCircleNextProg] at *
    dsimp only [BitAccessPre, ScanCircleNextPre, Fits, MinimapBaseSubEnv.mm,
      MinimapBaseSubEnv.rep, MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.idBits,
      MinimapBaseSubEnv.elemOff, MinimapBaseSubEnv.actOff, MinimapBaseSubEnv.schemeOff,
      MinimapBaseSubEnv.bufOff] at *
    rw [hfr_el] at *
    first
      | exact ⟨X, rfl, hv, hsub, hr, hx⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, by omega, hact_end, hv.baseFrontier_le⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, hv.idBits_succ_le_w, hsc_lt, hv.baseFrontier_le⟩
      | exact ⟨X, rfl, hv.toScanValid, hrnd, by assumption⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hsb_w, hbuf_lt, hfr_we⟩
      | exact hact_fits
      | exact hsc_fits
      | exact hbuf_fits
      | omega

/-- Bounded loop executing `fuel` steps of `transMatchStepProg` from index `r₀`. -/
@[expose] def transMatchLoopProg :
    (((((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d, r₀), fuel) => iterate transMatchStepProg d fuel r₀

/-- `transMatchStepProg` executes at least one memory step. -/
theorem memoryCost_transMatchStep_pos (d : (((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ) × ℕ)
    (r : ℕ) (s : Memory.State) : 1 ≤ memoryCost (transMatchStepProg (d, r)) s := by
  rcases d with ⟨⟨⟨⟨env, subIdx⟩, rOld⟩, xNew⟩, roundIdx⟩
  prog_cost [transMatchStepProg, readTransElemProg, memoryCost_readBitsAtGenProg]

/-- Uniform `Realizes .exact` certificate for `transMatchLoopProg`. -/
theorem realizes_transMatchLoop :
    Realizes .exact transMatchLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((d, r₀), fuel) s =>
        iterationSafe transMatchStepProg TransMatchStepPre w d fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_transMatchStep
    fun _ _ => memoryCost_transMatchStep_pos _ _ _

/-- `transMatchStepProg` preserves the memory frontier. -/
theorem frontier_transMatchStep {d a t} :
    ((Memory.spec 0).clientState t (transMatchStepProg (d, a))).frontier = t.frontier := by
  rcases d with ⟨⟨⟨⟨env, subIdx⟩, rOld⟩, xNew⟩, roundIdx⟩
  dsimp only [transMatchStepProg, readTransElemProg]
  split_ifs <;> repeat
    (first | rw [StateTransitionSpec.clientState_bind] | rw [clientState_readBitsAtGenProg] |
      rw [clientState_scanCircleNextProg] | rw [clientState_writeBitsAtGenProg] |
      rw [StateTransitionSpec.clientState_pure] | split_ifs)

/-- `transMatchStepProg` always returns `k + 1`. -/
theorem clientResult_transMatchStep (d : (((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ) × ℕ)
    (k : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (transMatchStepProg (d, k)) = k + 1 := by
  rcases d with ⟨⟨⟨⟨env, subIdx⟩, rOld⟩, xNew⟩, roundIdx⟩
  dsimp only [transMatchStepProg, readTransElemProg]
  split_ifs <;> repeat
    (first | rw [StateTransitionSpec.clientResult_bind] |
      rw [StateTransitionSpec.clientResult_pure] | split_ifs)

private theorem transMatchStepProg_buf_ft {X r val : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hr : r < env.mm.nLeaf) (hval : val < 2 ^ env.rep.slotBits) :
    Memory.FramedTriple env.mm.w s (do
      writeBitsAtGenProg
        (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits, env.rep.slotBits, env.mm.w⟩, val)
      pure (r + 1)) 4 env.writeRegion fun res s' =>
      res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits)
        env.rep.slotBits env.mm.w s'.mem = val ∧
      (∀ off width,
        (off + width ≤ env.bufOff + r * env.rep.slotBits ∨
          env.bufOff + (r + 1) * env.rep.slotBits ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  have hsb_w := base_slotBits_le_w hv
  have hmul := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hr
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hmul ⊢
  have hrb := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwf hsb_w
    (Nat.le_add_right _ _) (by
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
      wram_omega : env.bufOff + r * env.rep.slotBits + env.rep.slotBits ≤ env.bufEndBit)
    (val := val)
  have hwb := base_write_ft hv hwf hsb_w (base_buf_entry_lt hv hr)
    (bitPos := env.bufOff + r * env.rep.slotBits) (width := env.rep.slotBits) (val := val)
  framed_triple [hwb]
  exact ⟨rfl, hrb.1, rfl, hrb.2.2.1 hval, fun off wid db => hrb.2.2.2.1 off wid (by
    simp only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at db ⊢
    exact db)⟩

private theorem transMatchStepProg_ft_inactive {X subIdx roundIdx r : ℕ} {env : MinimapBaseSubEnv}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hr : r < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem)
    (hact0 : readBitsAt env.mm.streamBase (env.actOff +
      (if r = rOld.val then xNew.val else (((Cslib.BitString.subsetEquiv env.mm.uLeaf
        env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val.orderEmbOfFin
          ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
            ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).property ⟨r, hr⟩).val))
      1 env.mm.w s.mem = 0) :
    Memory.FramedTriple env.mm.w s
      (transMatchStepProg (((((env, subIdx), rOld.val), xNew.val), roundIdx), r))
      (4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) env.writeRegion fun res s' =>
      res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits)
        env.rep.slotBits env.mm.w s'.mem = 0 ∧
      (∀ off width,
        (off + width ≤ env.bufOff + r * env.rep.slotBits ∨
          env.bufOff + (r + 1) * env.rep.slotBits ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  have hr_el := readTransElemProg_ft (rOld := rOld.val) (xNew := xNew.val) hv hsub hr helem
  let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
  set a := if r = rOld.val then xNew.val else (S.val.orderEmbOfFin S.property ⟨r, hr⟩).val
  have ha_lt : a < env.mm.uLeaf := by
    dsimp only [a]
    split_ifs
    exacts [xNew.isLt, Fin.isLt _]
  have hact_bd : env.actOff + a < env.endBit := by
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    wram_omega
  have hr_act := (base_read_ft hv hact_bd (width := 1)).mono le_rfl
    fun _ _ h => And.intro (h.1.trans hact0) h.2
  have hwb := transMatchStepProg_buf_ft hv hwf hr (Nat.pow_pos two_pos)
  unfold transMatchStepProg
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hr_el hr_act hwb ⊢
  framed_triple [hr_el, hr_act, (by decide : (0 : ℕ) ≠ 1), hwb]

private theorem transMatchStepProg_ft_active {X subIdx roundIdx r : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf) (hr : r < env.mm.nLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : ∀ (i : Fin env.mm.uLeaf), IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)}
    (hA : ∀ u : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
        if b ∈ B then 1 else 0)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (haA : (sPrimeElemEquiv ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩) rOld hxNew ⟨r, hr⟩).val ∈ A) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let a := (sPrimeElemEquiv S rOld hxNew ⟨r, hr⟩).val
    let rm := DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) A B a
    Memory.FramedTriple env.mm.w s
      (transMatchStepProg (((((env, subIdx), rOld.val), xNew.val), roundIdx), r))
      (4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) env.writeRegion fun res s' =>
      res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits) env.rep.slotBits env.mm.w
        s'.mem = (match rm with | none => 0 | some b => 1 + b.val) ∧
      (∀ off width,
        (off + width ≤ env.bufOff + r * env.rep.slotBits ∨
          env.bufOff + (r + 1) * env.rep.slotBits ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S a rm
  have ha_eq : (if r = rOld.val then xNew.val else
      (S.val.orderEmbOfFin S.property ⟨r, hr⟩).val) = a.val := by
    dsimp only [a]
    rw [sPrimeElemEquiv_apply_val]
    split_ifs <;> simp_all [Fin.ext_iff]
  have hr_el := (readTransElemProg_ft (rOld := rOld.val) (xNew := xNew.val) hv hsub hr helem).mono
    le_rfl fun _ _ h => And.intro (h.1.trans ha_eq) h.2
  let act := fun z : ℕ => readBitsAt env.mm.streamBase (env.actOff + z) 1 env.mm.w s.mem
  let perm := fun z => readBitsAt env.mm.streamBase (env.schemeOff +
    (roundIdx * (env.mm.uLeaf + env.mm.nLeaf) + z) * (env.idBits + 1)) (env.idBits + 1)
    env.mm.w s.mem
  have hperm : ∀ z : Fin (env.mm.uLeaf + env.mm.nLeaf),
      perm z.val = (scheme ⟨roundIdx, hrnd⟩ z).val := fun z => by
    dsimp only [perm]
    rw [show env.schemeOff + (roundIdx * (env.mm.uLeaf + env.mm.nLeaf) + z.val) *
        (env.idBits + 1) = env.schemeOff + roundIdx * ((env.mm.uLeaf + env.mm.nLeaf) *
        (env.idBits + 1)) + z.val * (env.idBits + 1) by ring]
    exact hsch ⟨roundIdx, hrnd⟩ z
  have hpa_eq := hperm (Fin.castAdd env.mm.nLeaf a)
  have hpa_lt := (scheme ⟨roundIdx, hrnd⟩ (Fin.castAdd env.mm.nLeaf a)).isLt
  let N := env.mm.uLeaf + env.mm.nLeaf
  let nextZ := scanCircleNextIdx ((scanCircleStepPure act perm
    (scheme ⟨roundIdx, hrnd⟩ (Fin.castAdd env.mm.nLeaf a)).val)^[N] ⟨0, 0, N, 0, N, 0⟩)
  have hsc := scanCircleNextProg_ft hv.toScanValid hrnd hpa_lt
  have hnz_lt := (scanCircleStepPure_nextZ_spec (scheme ⟨roundIdx, hrnd⟩) A B a haA act perm
    (round_act_mem_iff A B hA hB) hperm).1
  have hsp := scanCircleStepPure_spec (scheme ⟨roundIdx, hrnd⟩) A B a haA act perm
    (round_act_mem_iff A B hA hB) hperm
  have hr_act := (base_read_ft hv (base_act_entry_lt env (a.isLt.trans_le (Nat.le_add_right _ _)))
    (width := 1)).mono le_rfl fun _ _ h =>
    And.intro (h.1.trans ((hA a).trans (ite_eq_left haA))) h.2
  have hr_pa := (base_read_ft hv (base_scheme_entry_lt env hrnd
      (a.isLt.trans_le (Nat.le_add_right _ _))) (width := env.idBits + 1)).mono
    le_rfl fun _ _ h => And.intro (h.1.trans hpa_eq) h.2
  change (if h : _ then _ else _) = rm at hsp
  unfold transMatchStepProg
  dsimp only [nextZ, act, perm, N] at hnz_lt hsp
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.actOff,
    MinimapBaseSubEnv.schemeOff, MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.bufOff]
    at hr_el hr_act hr_pa hsc hnz_lt hsp ⊢
  framed_triple [hr_el, hr_act, hr_pa, hpa_lt, hsc]
  · rename_i hge'
    set b : Fin env.mm.nLeaf := ⟨nextZ - env.mm.uLeaf, Nat.sub_lt_left_of_lt_add hge'.1 hnz_lt⟩
    have hrm_eq : rm = some b := ((dite_eq_left hge'.1).symm.trans hsp).symm
    have h2n : 2 * env.mm.nLeaf + 1 < 2 ^ env.rep.slotBits := hv.two_nLeaf_lt_slotBits
    have hb_lt : b.val < env.mm.nLeaf := b.isLt
    have hval_lt : 1 + b.val < 2 ^ env.rep.slotBits := by omega
    have hwb := transMatchStepProg_buf_ft hv hwf hr hval_lt (val := 1 + b.val)
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.bufOff] at hwb
    refine hwb.mono le_rfl fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
    exact h.2.2.2.1.trans (by simp [hrm_eq])
  · rename_i hneg
    have hrm_eq : rm = none := ((dite_eq_right fun h => hneg ⟨h, hnz_lt⟩).symm.trans hsp).symm
    have hwb := transMatchStepProg_buf_ft hv hwf hr (Nat.pow_pos two_pos) (val := 0)
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.bufOff] at hwb
    refine hwb.mono le_rfl fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
    exact h.2.2.2.1.trans (by simp [hrm_eq])
  · omega

private theorem transMatchStepProg_ft {X subIdx roundIdx r : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf) (hr : r < env.mm.nLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : ∀ (i : Fin env.mm.uLeaf), IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)}
    (hA : ∀ u : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
        if b ∈ B then 1 else 0)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let a := (sPrimeElemEquiv S rOld hxNew ⟨r, hr⟩).val
    let rm := DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) A B a
    Memory.FramedTriple env.mm.w s
      (transMatchStepProg (((((env, subIdx), rOld.val), xNew.val), roundIdx), r))
      (4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) env.writeRegion fun res s' =>
      res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits) env.rep.slotBits env.mm.w
        s'.mem = (match rm with | none => 0 | some b => 1 + b.val) ∧
      (∀ off width,
        (off + width ≤ env.bufOff + r * env.rep.slotBits ∨
          env.bufOff + (r + 1) * env.rep.slotBits ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S a rm
  by_cases haA : a ∈ A
  · exact transMatchStepProg_ft_active hv hwf hsub hrnd hr helem hsch hA hB hxNew haA
  · have hrm : rm = none := DynamicMatching.roundMatchOpt_eq_none_of_not_mem _ A B haA
    have ha_eq : (if r = rOld.val then xNew.val else
        (S.val.orderEmbOfFin S.property ⟨r, hr⟩).val) = a.val := by
      dsimp only [a]
      rw [sPrimeElemEquiv_apply_val]
      split_ifs <;> simp_all [Fin.ext_iff]
    have hact0 : readBitsAt env.mm.streamBase (env.actOff +
        (if r = rOld.val then xNew.val else
          (S.val.orderEmbOfFin S.property ⟨r, hr⟩).val)) 1 env.mm.w s.mem = 0 := by
      rw [ha_eq, hA a, ite_eq_right haA]
    simpa only [hrm] using transMatchStepProg_ft_inactive hv hwf hsub hr helem hact0

private theorem transMatch_preserve_ctx {X fr : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X fr) (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : ∀ (i : Fin env.mm.uLeaf), IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)}
    (hA : ∀ u : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
        if b ∈ B then 1 else 0)
    (hdt : ∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem ∧
    (∀ (i : Fin env.mm.uLeaf), IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) t.mem) ∧
    (∀ u : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w t.mem = if u ∈ A then 1 else 0) ∧
    (∀ b : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w t.mem =
        if b ∈ B then 1 else 0) := by
  refine ⟨fun sj r => ?_, fun i z => ?_, fun u => ?_, fun b => ?_⟩
  · have hsi : sj.val < env.scan.elem.base.chooseUn := by
      rw [hv.chooseUn_eq]
      exact sj.isLt
    obtain ⟨_, hhi, hend⟩ := env.scan.elem.elemEntry_bounds hsi r.isLt
    have heb := hv.elem_buf_disjoint
    dsimp only [MinimapBaseSubEnv.mm] at *
    exact (hdt _ _ (by wram_omega)).trans (helem sj r)
  · have hi := i.isLt
    have hz := z.isLt
    have h1 := StrideOmega.mul_add_le_of_lt (s := env.mm.uLeaf + env.mm.nLeaf) hi
    have h2 := StrideOmega.mul_add_le_of_lt (s := env.idBits + 1)
      (by omega : i.val * (env.mm.uLeaf + env.mm.nLeaf) + z.val <
        env.mm.uLeaf * (env.mm.uLeaf + env.mm.nLeaf))
    have hsb := hv.scheme_buf_disjoint
    dsimp only [MinimapBaseSubEnv.mm] at *
    rw [show env.schemeOff + i.val * ((env.scan.elem.base.ctx.env.uLeaf +
        env.scan.elem.base.ctx.env.nLeaf) * (env.idBits + 1)) +
        z.val * (env.idBits + 1) = env.schemeOff +
        (i.val * (env.scan.elem.base.ctx.env.uLeaf + env.scan.elem.base.ctx.env.nLeaf) + z.val) *
        (env.idBits + 1) by ring]
    refine (hdt _ _ (by wram_omega)).trans ?_
    convert hsch i z using 2
    ring
  · have hu := u.isLt
    have hab := hv.act_buf_disjoint
    dsimp only [MinimapBaseSubEnv.mm] at *
    exact (hdt _ _ (by wram_omega)).trans (hA u)
  · have hb := b.isLt
    have hab := hv.act_buf_disjoint
    dsimp only [MinimapBaseSubEnv.mm] at *
    exact (hdt _ _ (by wram_omega)).trans (hB b)

/-- `Memory.FramedTriple` specification for `transMatchLoopProg`, recording round matches for all
balls of `S'` into `buf[0..nLeaf)` in cost `(4 * (uLeaf + nLeaf) + 16) * nLeaf` within
`env.writeRegion`. -/
theorem transMatchLoopProg_ft {X subIdx roundIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : ∀ (i : Fin env.mm.uLeaf), IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (A : Finset (Fin env.mm.uLeaf)) (B : Finset (Fin env.mm.nLeaf))
    (hA : ∀ u : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
        if b ∈ B then 1 else 0) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let f := sPrimeElemEquiv S rOld hxNew
    let π := scheme ⟨roundIdx, hrnd⟩
    iterationSafe transMatchStepProg TransMatchStepPre env.mm.w
      ((((env, subIdx), rOld.val), xNew.val), roundIdx) env.mm.nLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s
      (transMatchLoopProg ((((((env, subIdx), rOld.val), xNew.val), roundIdx), 0), env.mm.nLeaf))
      ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ r : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.bufOff + r.val * env.rep.slotBits)
          env.rep.slotBits env.mm.w s'.mem =
          match DynamicMatching.roundMatchOpt π A B (f r).val with
          | none => 0
          | some b => 1 + b.val) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S f π
  dsimp only [transMatchLoopProg]
  refine Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := transMatchStepProg)
    (safe := TransMatchStepPre) (d := ((((env, subIdx), rOld.val), xNew.val), roundIdx))
    (n := env.mm.nLeaf) (a₀ := 0) (c := 4 * (env.mm.uLeaf + env.mm.nLeaf) + 16)
    (S := env.writeRegion)
    (fun k r t => r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ j : Fin env.mm.nLeaf, j.val < k →
        readBitsAt env.mm.streamBase (env.bufOff + j.val * env.rep.slotBits)
          env.rep.slotBits env.mm.w t.mem =
          match DynamicMatching.roundMatchOpt π A B (f j).val with
          | none => 0 | some b => 1 + b.val) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w t.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem))
    ⟨rfl, hwf, rfl, fun j h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk r t ⟨hr, hwft, hfrt, hj, hdt⟩ _ => by
      subst r
      have hvt : env.Valid X t.frontier := hfrt.symm ▸ hv
      obtain ⟨helem_t, hsch_t, hAt, hBt⟩ := transMatch_preserve_ctx hv helem hsch hA hB hdt
      have hst := transMatchStepProg_ft hvt hwft hsub hrnd hk helem_t hsch_t hAt hBt hxNew
      refine ⟨⟨X, rfl, hvt, hsub, xNew.isLt, hrnd, hk⟩, hst.mono le_rfl
        fun res t' ⟨hr', hwft', hfrt', hbuf', hdt'⟩ =>
          ⟨hr', hwft', hfrt'.trans hfrt, fun j hjk => ?_,
          fun off wid hb => (hdt' off wid (by
            have hjm := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hk
            rw [Nat.add_mul, Nat.one_mul]
            dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hjm ⊢
            wram_omega)).trans (hdt off wid hb)⟩⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with heq | hlt
      · obtain rfl : j = ⟨k, hk⟩ := Fin.ext heq
        exact hbuf'
      · have hm := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hlt
        rw [hdt' _ _ (Or.inl (by
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left hm _))]
        exact hj j hlt)
    (fun _ t ⟨_, hwft, hfrt, hj, hdt⟩ _ => ⟨hwft, hfrt, fun r => hj r r.isLt, hdt⟩)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
