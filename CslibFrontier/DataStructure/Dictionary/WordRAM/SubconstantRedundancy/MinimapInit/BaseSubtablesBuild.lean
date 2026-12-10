/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtables
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.PowChoose
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Ring

/-!
# Shared `Minimap` Base-Subtables Build Loops on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024, Section 3.4 and
Lemma 3.7], [arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1)), compiling and verifying
Stage 4c over `MinimapBaseSubEnv`: running all `uLeaf` dynamic-matching rounds for one subset row
(`runRoundLoopProg`), looping across all `chooseUn` subsets (`initSubTabLoopProg`), and composing
`initPowKProg`, `initChooseProg`, `initElemProg`, and `initSubTabLoopProg` into
`initBaseSubtablesGenProg` to produce `MinimapTablesRep` and `ChooseTabRep`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initBaseSubtablesCost`: worst-case
  deterministic memory cost bound for `initBaseSubtablesGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initBaseSubtablesGenProg`: Word-RAM
  program initializing `powK`, persistent `chooseTab`, scratch `elemTab`, and `subTab`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InitBaseSubtablesPre`: safety
  precondition for `initBaseSubtablesGenProg` at machine word width `w`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_initBaseSubtablesGen`:
  uniform `Realizes .exact` certificate for `initBaseSubtablesGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initBaseSubtablesGenProg_ft`:
  `Memory.FramedTriple` specification establishing `MinimapTablesRep`, `ChooseTabRep`,
  `ElemTabRep`, and `schemeSlice` preservation within `env.writeRegion`.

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

/-! ### 1. Shared layout, iteration, and preservation helpers -/

private abbrev SchemeRep (env : MinimapBaseSubEnv)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf) (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
    (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
    (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) mem

private abbrev RoundSubTabRep (env : MinimapBaseSubEnv) (subIdx : ℕ)
    (hsub : subIdx < env.mm.uLeaf.choose env.mm.nLeaf)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf) (A : Finset (Fin env.mm.uLeaf))
    (mem : ℕ → ℕ) : Prop :=
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hsub⟩
  ∀ u : Fin env.mm.uLeaf,
    readBitsAt env.mm.streamBase
      (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits)
      env.mm.subEntryBits env.mm.w mem =
      if hu : u ∈ S.val \ A then
        1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, (mem_sdiff.mp hu).1⟩).val +
          env.mm.nLeaf * (DynamicMatching.matching scheme S.val S.property.le
            ⟨u, (mem_sdiff.mp hu).1⟩).val
      else 0

private abbrev RowDisjFrom (env : MinimapBaseSubEnv) (subIdx : ℕ) (s t : Memory.State) : Prop :=
  ∀ off width,
    (off + width ≤ env.mm.subTabOff + subIdx * env.mm.uLeaf * env.mm.subEntryBits ∨
      env.mm.subTabOff + (subIdx + 1) * env.mm.uLeaf * env.mm.subEntryBits ≤ off) →
    (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem

private theorem frontier_clientState_iterate {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (hstep : ∀ a s, ((Memory.spec 0).clientState s (body (d, a))).frontier = s.frontier)
    (n : ℕ) (a : σ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (iterate body d n a)).frontier = s.frontier :=
  iterate_invariant_of body d (fun _ _ t => t.frontier = s.frontier)
    (fun _ a t ht => (hstep a t).trans ht) rfl

private theorem iterationSafe_succ {δ : Type} {body : δ × ℕ → Memory.Prog ℕ}
    {safe : ℕ → δ × ℕ → Memory.State → Prop} {w : ℕ} {d : δ} {n : ℕ} {s : Memory.State}
    {Inv : ℕ → Memory.State → Prop} (h0 : Inv 0 s)
    (hstep : ∀ k < n, ∀ t, Inv k t → safe w (d, k) t ∧
      (Memory.spec 0).clientResult t (body (d, k)) = k + 1 ∧
      Inv (k + 1) ((Memory.spec 0).clientState t (body (d, k)))) :
    iterationSafe body safe w d n 0 s :=
  iterationSafe_of_invariant (fun k a t => a = k ∧ Inv k t) ⟨rfl, h0⟩
    fun k hk a t ⟨heq, ht⟩ => by
      cases heq
      exact ⟨(hstep _ hk t ht).1, (hstep _ hk t ht).2.1, (hstep _ hk t ht).2.2⟩

private theorem mmSubTabOff_le_tablesEndOff (env : MinimapBaseSubEnv) :
    mmSubTabOff env.mm ≤ mmTablesEndOff env.mm env.rep := by
  wram_omega

private theorem subTab_disj_act {X fr subIdx : ℕ} {env : MinimapBaseSubEnv}
    (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn) (u : Fin env.mm.uLeaf) :
    env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits +
      env.mm.subEntryBits ≤ env.actOff ∨
    env.scan.actEndBit ≤ env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
      env.mm.subEntryBits := by
  have hda := hv.tables_act_disjoint
  obtain ⟨_, hhi⟩ := hv.toScanValid.subTab_hi_le_tables hsub
  have hm := StrideOmega.mul_add_le_of_lt (s := env.mm.subEntryBits) u.isLt
  have hmul : (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits + env.mm.subEntryBits ≤
      (subIdx + 1) * env.mm.uLeaf * env.mm.subEntryBits := by
    simp only [Nat.add_mul, Nat.one_mul] at hm ⊢
    omega
  have hsub_eq := hv.subTabOff_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  have hlo : env.scan.elem.base.ctx.env.mmTabBitOff ≤ env.scan.elem.base.ctx.env.subTabOff := by
    rw [hsub_eq]
    dsimp only [mmSubTabOff]
    omega
  wram_omega

private theorem subTab_entry_in_tables {X fr subIdx a : ℕ} {env : MinimapBaseSubEnv}
    (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn) (ha : a < env.mm.uLeaf) :
    env.mm.mmTabBitOff ≤ env.mm.subTabOff + (subIdx * env.mm.uLeaf + a) * env.mm.subEntryBits ∧
    env.mm.subTabOff + (subIdx * env.mm.uLeaf + a) * env.mm.subEntryBits + env.mm.subEntryBits ≤
      mmTablesEndOff env.mm env.rep := by
  have ⟨hlo_tab, hhi⟩ := hv.toScanValid.subTab_hi_le_tables hsub
  have hm := StrideOmega.mul_add_le_of_lt (s := env.mm.subEntryBits) ha
  have hsub_eq := hv.subTabOff_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [Nat.add_mul]
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hhi
  exact ⟨by omega, by wram_omega⟩

private theorem preserve_scheme {X fr : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X fr) (hsch : SchemeRep env scheme s.mem)
    (hdisj : ∀ off width,
      (off + width ≤ env.mm.mmTabBitOff ∨ mmTablesEndOff env.mm env.rep ≤ off) →
      (off + width ≤ env.scan.elem.base.chooseOff ∨ env.scan.elem.base.chooseEndBit ≤ off) →
      (off + width ≤ env.elemOff ∨ env.scan.elem.elemEndBit ≤ off) →
      (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
      (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    SchemeRep env scheme t.mem := fun i z => by
  have hi : i.val * (env.mm.uLeaf + env.mm.nLeaf) + z.val <
      env.mm.uLeaf * (env.mm.uLeaf + env.mm.nLeaf) := by
    have := StrideOmega.mul_add_le_of_lt (s := env.mm.uLeaf + env.mm.nLeaf) i.isLt
    omega
  have hmul := StrideOmega.mul_add_le_of_lt (s := env.idBits + 1) hi
  have hst := hv.scheme_tables_disjoint
  have hsc := hv.scheme_choose_disjoint
  have hse := hv.scheme_elem_disjoint
  have hsa := hv.scheme_act_disjoint
  have hsb := hv.scheme_buf_disjoint
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [show env.schemeOff + i.val * ((env.scan.elem.base.ctx.env.uLeaf +
      env.scan.elem.base.ctx.env.nLeaf) * (env.idBits + 1)) +
      z.val * (env.idBits + 1) = env.schemeOff +
      (i.val * (env.scan.elem.base.ctx.env.uLeaf + env.scan.elem.base.ctx.env.nLeaf) +
      z.val) * (env.idBits + 1) by ring]
  refine (hdisj _ _ (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
    (by wram_omega)).trans ?_
  convert hsch i z using 2
  ring

private theorem preserve_elem_ctx {X fr : ℕ} {env : MinimapBaseSubEnv} {s t : Memory.State}
    (hv : env.Valid X fr) (helem : ElemTabRep env.scan.elem s.mem)
    (hdisj : ∀ off width,
      (off + width ≤ env.mm.mmTabBitOff ∨ mmTablesEndOff env.mm env.rep ≤ off) →
      (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
      (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem := fun si r => by
  have := hv.idBits_pos
  have hsi : si.val < env.scan.elem.base.chooseUn := by
    rw [hv.chooseUn_eq]
    exact si.isLt
  have hi : si.val * env.mm.nLeaf + r.val < env.chooseUn * env.mm.nLeaf := by
    have := StrideOmega.mul_add_le_of_lt (s := env.scan.elem.base.ctx.env.nLeaf) hsi
    dsimp only [MinimapBaseSubEnv.mm] at *
    wram_omega
  have hmul := StrideOmega.mul_add_le_of_lt (s := env.idBits) hi
  have hte := hv.tables_elem_disjoint
  have hea := hv.elem_act_disjoint
  have heb := hv.elem_buf_disjoint
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  exact (hdisj _ _ (by wram_omega) (by wram_omega) (by wram_omega)).trans (helem si r)

private theorem runRound_preserve_ctx {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn)
    (helem : ElemTabRep env.scan.elem s.mem) (hsch : SchemeRep env scheme s.mem)
    (hdisj : RowDisjFrom env subIdx s t) :
    ElemTabRep env.scan.elem t.mem ∧ SchemeRep env scheme t.mem := by
  obtain ⟨_, hhi⟩ := hv.toScanValid.subTab_hi_le_tables hsub
  have hsub_eq := hv.subTabOff_eq
  dsimp only [RowDisjFrom, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  have hlo : env.scan.elem.base.ctx.env.mmTabBitOff ≤ env.scan.elem.base.ctx.env.subTabOff := by
    rw [hsub_eq]
    dsimp only [mmSubTabOff]
    omega
  have hsub_disj : ∀ off width,
      (off + width ≤ env.scan.elem.base.ctx.env.mmTabBitOff ∨
        mmTablesEndOff env.scan.elem.base.ctx.env env.scan.elem.base.ctx.layout ≤ off) →
      (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
      (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      readBitsAt env.scan.elem.base.ctx.env.streamBase off width env.scan.elem.base.ctx.env.w
          t.mem =
        readBitsAt env.scan.elem.base.ctx.env.streamBase off width
          env.scan.elem.base.ctx.env.w s.mem := fun o w dt da db => by
    have h1 : env.scan.elem.base.ctx.env.subTabOff ≤
        env.scan.elem.base.ctx.env.subTabOff +
          subIdx * env.scan.elem.base.ctx.env.uLeaf * env.scan.elem.base.ctx.env.subEntryBits :=
      Nat.le_add_right _ _
    exact hdisj o w (by
      rcases dt with a | a
      · left
        omega
      · right
        omega) da db
  exact ⟨preserve_elem_ctx hv helem hsub_disj,
    preserve_scheme hv hsch fun o w dt _ _ da db => hsub_disj o w dt da db⟩

/-! ### 2. Multi-round dynamic-matching loop (`runRoundLoopProg`) -/

private def runRoundStepProg : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, subIdx), roundIdx) =>
    if env.mm.nLeaf = 0 then do
      let _ ← matchRoundLoopProg (((env, subIdx, roundIdx), 0), 1)
      pure (roundIdx + 1)
    else do
      let _ ← matchRoundLoopProg (((env, subIdx, roundIdx), 0), env.mm.nLeaf)
      let _ ← commitRoundLoopProg (((env, subIdx), 0), env.mm.nLeaf)
      pure (roundIdx + 1)

private def RunRoundStepPre (w : ℕ) : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, subIdx), roundIdx), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ subIdx < env.chooseUn ∧ roundIdx < env.mm.uLeaf

private theorem realizes_runRoundStep :
    Realizes .exact runRoundStepProg WordEncoding.encode WordEncoding.encode
      RunRoundStepPre (fun _ _ => 0) := by
  realize [realizes_matchRoundLoop, realizes_commitRoundLoop]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, subIdx⟩, roundIdx⟩
    obtain ⟨X, hew, hv, hsub, hrnd⟩ := h
    subst hew
    have hw1 : 1 < 2 ^ env.mm.w := (by decide : 1 < 2 ^ 1).trans_le
      (Nat.pow_le_pow_right two_pos hv.w_pos)
    have := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv.uLeaf_add_nLeaf_lt_pow
    have := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hv.uLeaf_add_nLeaf_lt_pow
    have := hv.nLeaf_pos
    have hm_fr : ((Memory.spec 0).clientState s
        (matchRoundLoopProg (((env, subIdx, roundIdx), 0), env.mm.nLeaf))).frontier =
        s.frontier :=
      frontier_clientState_iterate matchRoundStepProg _
        (fun _ _ => frontier_matchRoundStep) _ _ _
    have hm_safe : iterationSafe matchRoundStepProg MatchRoundStepPre env.mm.w
        (env, subIdx, roundIdx) env.mm.nLeaf 0 s :=
      iterationSafe_succ (Inv := fun _ t => env.Valid X t.frontier) hv fun k hk t hvt =>
        ⟨⟨X, rfl, hvt, hsub, hrnd, hk⟩, clientResult_matchRoundStep _ _ _,
          frontier_matchRoundStep.symm ▸ hvt⟩
    have hc_safe : iterationSafe commitRoundStepProg CommitRoundStepPre env.mm.w (env, subIdx)
        env.mm.nLeaf 0 ((Memory.spec 0).clientState s
          (matchRoundLoopProg (((env, subIdx, roundIdx), 0), env.mm.nLeaf))) :=
      iterationSafe_succ (Inv := fun _ t => env.Valid X t.frontier) (hm_fr.symm ▸ hv)
        fun k hk t hvt => ⟨⟨X, rfl, hvt, hsub, hk⟩, clientResult_commitRoundStep _ _ _,
          frontier_commitRoundStep.symm ▸ hvt⟩
    dsimp only [MinimapBaseSubEnv.mm] at *
    first
      | exact hm_safe
      | exact hc_safe
      | exact False.elim (by omega)
      | wram_omega

private def runRoundLoopProg : ((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((es, r₀), fuel) => iterate runRoundStepProg es fuel r₀

private theorem memoryCost_runRoundStep_pos (x : (MinimapBaseSubEnv × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (runRoundStepProg x) s := by
  rcases x with ⟨⟨env, subIdx⟩, roundIdx⟩
  dsimp only [runRoundStepProg]
  have := memoryCost_matchRoundStep_pos (env, subIdx, roundIdx) 0 s
  split_ifs with h0
  · prog_cost [matchRoundLoopProg, iterate]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    prog_cost [matchRoundLoopProg, hk, iterate]

private theorem realizes_runRoundLoop :
    Realizes .exact runRoundLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((es, r₀), fuel) s =>
        iterationSafe runRoundStepProg RunRoundStepPre w es fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_runRoundStep
    memoryCost_runRoundStep_pos

private theorem frontier_runRoundStep {d a t} :
    ((Memory.spec 0).clientState t (runRoundStepProg (d, a))).frontier = t.frontier := by
  rcases d with ⟨env, subIdx⟩
  dsimp only [runRoundStepProg, matchRoundLoopProg, commitRoundLoopProg]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    exact frontier_clientState_iterate matchRoundStepProg _
      (fun _ _ => frontier_matchRoundStep) _ _ _
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
    rw [frontier_clientState_iterate commitRoundStepProg _ (fun _ _ => frontier_commitRoundStep),
      frontier_clientState_iterate matchRoundStepProg _ (fun _ _ => frontier_matchRoundStep)]

private theorem runRoundStepProg_ft {X subIdx roundIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem) (hsch : SchemeRep env scheme s.mem)
    (hA_sub : (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv env.mm.uLeaf
      env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val Finset.univ roundIdx).1 ⊆
      ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val)
    (A_eq : ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1
      env.mm.w s.mem = if u ∈ (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv
        env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val
        Finset.univ roundIdx).1 then 1 else 0)
    (B_eq : ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase
      (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
      if b ∈ (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv env.mm.uLeaf
        env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val Finset.univ roundIdx).2
      then 1 else 0)
    (hsubA : RoundSubTabRep env subIdx (hv.chooseUn_eq ▸ hsub) scheme
      (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv env.mm.uLeaf
        env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val Finset.univ roundIdx).1 s.mem) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let st' := DynamicMatching.stateAt scheme S.val Finset.univ (roundIdx + 1)
    Memory.FramedTriple env.mm.w s (runRoundStepProg ((env, subIdx), roundIdx))
      ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 12 * env.mm.nLeaf)
      env.writeRegion fun res s' =>
      res = roundIdx + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      st'.1 ⊆ S.val ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
          if u ∈ st'.1 then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s'.mem =
          if b ∈ st'.2 then 1 else 0) ∧
      RoundSubTabRep env subIdx (hv.chooseUn_eq ▸ hsub) scheme st'.1 s'.mem ∧
      RowDisjFrom env subIdx s s' := by
  intro si S st'
  obtain ⟨_, t, _, _, hhm, _, hwft, hfrt, hbuft, hsubt, hdt⟩ :=
    (matchRoundLoopProg_ft hv hwf hsub hrnd helem hsch A_eq B_eq hsubA).2.exists_eq
  have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
  have hdisj_t : RowDisjFrom env subIdx s t := fun o w ds _ db => hdt o w db ds
  have hctx := runRound_preserve_ctx hv hsub helem hsch hdisj_t
  have hta := hv.tables_act_disjoint
  have hab := hv.act_buf_disjoint
  obtain ⟨_, hrow_hi⟩ := hv.toScanValid.subTab_hi_le_tables hsub
  have hsub_eq := hv.subTabOff_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  have hlo : env.scan.elem.base.ctx.env.mmTabBitOff ≤ env.scan.elem.base.ctx.env.subTabOff := by
    rw [hv.subTabOff_eq]
    exact Nat.le_add_right _ _
  have hrow_lo := hlo.trans (Nat.le_add_right env.scan.elem.base.ctx.env.subTabOff
    (subIdx * env.scan.elem.base.ctx.env.uLeaf * env.scan.elem.base.ctx.env.subEntryBits))
  have hAt : ∀ u : Fin env.scan.elem.base.ctx.env.uLeaf,
      readBitsAt env.scan.elem.base.ctx.env.streamBase (env.actOff + u.val) 1
        env.scan.elem.base.ctx.env.w t.mem =
        if u ∈ (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).1 then 1 else 0 :=
    fun u => (hdt _ _ (by wram_omega) (by wram_omega)).trans (A_eq u)
  have hBt : ∀ b : Fin env.scan.elem.base.ctx.env.nLeaf,
      readBitsAt env.scan.elem.base.ctx.env.streamBase
        (env.actOff + env.scan.elem.base.ctx.env.uLeaf + b.val) 1
        env.scan.elem.base.ctx.env.w t.mem =
        if b ∈ (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).2 then 1 else 0 :=
    fun b => (hdt _ _ (by wram_omega) (by wram_omega)).trans (B_eq b)
  obtain ⟨_, t', _, _, hcm, _, hwft', hfrt', hAt', hBt', hdt'⟩ :=
    (commitRoundLoopProg_ft hv_t hwft hsub hctx.1 (scheme ⟨roundIdx, hrnd⟩)
      hAt hBt hbuft hA_sub).2.exists_eq
  have hn0 : env.mm.nLeaf ≠ 0 := Nat.ne_of_gt hv.nLeaf_pos
  unfold runRoundStepProg
  dsimp only
  rw [ite_eq_right hn0]
  dsimp only [MinimapBaseSubEnv.mm] at hhm hcm ⊢
  framed_walk
  have hst' : st' = DynamicMatching.roundStep (scheme ⟨roundIdx, hrnd⟩)
      (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx) :=
    DynamicMatching.stateAt_succ_of_lt scheme S.val Finset.univ hrnd
  have hsub'_sub : st'.1 ⊆ S.val := by
    rw [hst', DynamicMatching.roundStep_fst]
    exact (filter_subset _ _).trans hA_sub
  refine ⟨rfl, hwft', hfrt'.trans hfrt, hsub'_sub, hst' ▸ hAt', hst' ▸ hBt', fun u => ?_,
    fun off wid ds da db => (hdt' off wid da).trans (hdt off wid db ds)⟩
  have hsdu := subTab_disj_act hv hsub u
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [hdt' _ _ (by wram_omega), hsubt u, hst']

private abbrev RunRoundLoopInv (env : MinimapBaseSubEnv) (subIdx : ℕ)
    (hsub : subIdx < env.mm.uLeaf.choose env.mm.nLeaf)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf) (s : Memory.State)
    (k r : ℕ) (t : Memory.State) : Prop :=
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hsub⟩
  let st := DynamicMatching.stateAt scheme S.val Finset.univ k
  r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧ st.1 ⊆ S.val ∧
  (∀ u : Fin env.mm.uLeaf,
    readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w t.mem =
      if u ∈ st.1 then 1 else 0) ∧
  (∀ b : Fin env.mm.nLeaf,
    readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w t.mem =
      if b ∈ st.2 then 1 else 0) ∧
  RoundSubTabRep env subIdx hsub scheme st.1 t.mem ∧ RowDisjFrom env subIdx s t

private theorem runRoundLoopProg_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : SchemeRep env scheme s.mem)
    (A_eq : ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1
      env.mm.w s.mem =
      if u ∈ ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val then 1 else 0)
    (B_eq : ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase
      (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem = 1)
    (hsub0 : ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase
      (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits)
      env.mm.subEntryBits env.mm.w s.mem = 0) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    iterationSafe runRoundStepProg RunRoundStepPre env.mm.w (env, subIdx) env.mm.uLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (runRoundLoopProg (((env, subIdx), 0), env.mm.uLeaf))
      (((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 12 * env.mm.nLeaf) *
        env.mm.uLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s'.mem =
          if hu : u ∈ S.val then
            1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
              env.mm.nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val
          else 0) ∧
      RowDisjFrom env subIdx s s' := by
  intro si S
  dsimp only [runRoundLoopProg]
  exact Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := runRoundStepProg)
    (safe := RunRoundStepPre) (d := (env, subIdx)) (n := env.mm.uLeaf) (a₀ := 0)
    (c := (4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 12 * env.mm.nLeaf)
    (S := env.writeRegion) (RunRoundLoopInv env subIdx (hv.chooseUn_eq ▸ hsub) scheme s)
    ⟨rfl, hwf, rfl, by simp [DynamicMatching.stateAt_zero],
      fun u => by simp [DynamicMatching.stateAt_zero, A_eq u],
      fun b => by simp [DynamicMatching.stateAt_zero, B_eq b],
      fun u => by simp [DynamicMatching.stateAt_zero, hsub0 u],
      fun _ _ _ _ _ => rfl⟩
    (fun k hk r t ⟨hr, hwft, hfrt, hsubA, hAt, hBt, hsubt, hdisjt⟩ _ => by
      subst r
      have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
      obtain ⟨helem_t, hsch_t⟩ := runRound_preserve_ctx hv hsub helem hsch hdisjt
      have hst := runRoundStepProg_ft hv_t hwft hsub hk helem_t hsch_t hsubA hAt hBt hsubt
      exact ⟨⟨X, rfl, hv_t, hsub, hk⟩, hst.mono le_rfl fun _ t' ⟨hr', hwft', hfrt', hsub',
          hAt', hBt', hsubt', hdt'⟩ => ⟨hr', hwft', hfrt'.trans hfrt, hsub', hAt', hBt',
        hsubt', fun o w ds da db => (hdt' o w ds da db).trans (hdisjt o w ds da db)⟩⟩)
    (fun _ t ⟨_, hwft, hfrt, _, _, _, hsubt, hdisjt⟩ _ => by
      have hemp : (DynamicMatching.stateAt scheme S.val Finset.univ env.mm.uLeaf).1 = ∅ :=
        DynamicMatching.stateAt_balls_eq_empty scheme (by simp [S.property])
          (by simpa [S.property] using hv.nLeaf_le_uLeaf)
      refine ⟨hwft, hfrt, fun u => ?_, hdisjt⟩
      have hsub_u := hsubt u
      by_cases huS : u ∈ S.val
      · have hu' : u ∈ S.val \ (DynamicMatching.stateAt scheme S.val Finset.univ
            env.mm.uLeaf).1 := mem_sdiff.mpr ⟨huS, hemp ▸ Finset.notMem_empty _⟩
        dsimp only [si, S] at hu' huS ⊢
        rw [dite_eq_left hu'] at hsub_u
        rw [dite_eq_left huS]
        exact hsub_u
      · have hu' : u ∉ S.val \ (DynamicMatching.stateAt scheme S.val Finset.univ
            env.mm.uLeaf).1 := fun hm => huS (mem_sdiff.mp hm).1
        dsimp only [si, S] at hu' huS ⊢
        rw [dite_eq_right hu'] at hsub_u
        rw [dite_eq_right huS]
        exact hsub_u)

/-! ### 3. Outer `subTab` initialization loop (`initSubTabLoopProg`) -/

private def initSubRowStepProg : MinimapBaseSubEnv × ℕ → Memory.Prog ℕ
  | (env, subIdx) =>
    if env.mm.uLeaf = 0 then do
      let _ ← matchRoundLoopProg (((env, subIdx, 0), 0), 1)
      pure (subIdx + 1)
    else do
      clearSubActProg (env.scan, subIdx)
      setActBinsProg env.scan
      setActBallsProg (env.scan, subIdx)
      let _ ← runRoundLoopProg (((env, subIdx), 0), env.mm.uLeaf)
      pure (subIdx + 1)

private def InitSubRowStepPre (w : ℕ) : MinimapBaseSubEnv × ℕ → Memory.State → Prop
  | (env, subIdx), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
      ElemTabRep env.scan.elem s.mem ∧ subIdx < env.chooseUn

private theorem scanSetup_wf_elem {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem) :
    let t1 := (Memory.spec 0).clientState s (clearSubActProg (env.scan, subIdx))
    let t2 := (Memory.spec 0).clientState t1 (setActBinsProg env.scan)
    let t3 := (Memory.spec 0).clientState t2 (setActBallsProg (env.scan, subIdx))
    Memory.WellFormed env.mm.w t1 ∧ t1.frontier = s.frontier ∧
    Memory.WellFormed env.mm.w t2 ∧ t2.frontier = s.frontier ∧ ElemTabRep env.scan.elem t2.mem ∧
    (∀ u < env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u) 1 env.mm.w t2.mem = 0) ∧
    Memory.WellFormed env.mm.w t3 ∧ t3.frontier = s.frontier ∧
    ElemTabRep env.scan.elem t3.mem := by
  have hc := clearSubActProg_ft hv.toScanValid hwf hsub
  obtain ⟨_, _, _, hwf1, hfr1, _, ha1, hd1⟩ := framedTriple_iff_realization.mp hc
  obtain ⟨_, _⟩ := hv.toScanValid.subTab_hi_le_tables hsub
  have hlo : env.scan.elem.base.ctx.env.mmTabBitOff ≤ env.scan.elem.base.ctx.env.subTabOff := by
    rw [hv.subTabOff_eq]
    exact Nat.le_add_right _ _
  have helem1 : ElemTabRep env.scan.elem
      ((Memory.spec 0).clientState s (clearSubActProg (env.scan, subIdx))).mem :=
    preserve_elem_ctx hv helem fun o w dt da _ => by
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
      have hrow_lo := hlo.trans (Nat.le_add_right env.scan.elem.base.ctx.env.subTabOff
        (subIdx * env.scan.elem.base.ctx.env.uLeaf * env.scan.elem.base.ctx.env.subEntryBits))
      have da' : o + w ≤ env.scan.actOff ∨
          env.scan.actOff + env.scan.elem.base.ctx.env.uLeaf ≤ o := by
        dsimp only [MinimapBaseSubEnv.actOff, MinimapScanEnv.actEndBit] at da
        rw [← Nat.add_assoc] at da
        exact da.imp_right fun h =>
          (Nat.le_add_right (env.scan.actOff + env.scan.elem.base.ctx.env.uLeaf)
            env.scan.elem.base.ctx.env.nLeaf).trans h
      exact hd1 o w (by omega) da'
  have hb := setActBinsProg_ft (hfr1.symm ▸ hv.toScanValid) hwf1
  obtain ⟨_, _, _, hwf2, hfr2, _, hd2⟩ := framedTriple_iff_realization.mp hb
  have helem2 : ElemTabRep env.scan.elem
      ((Memory.spec 0).clientState _ (setActBinsProg env.scan)).mem :=
    preserve_elem_ctx hv helem1 fun o w _ da _ => hd2 o w (by wram_omega)
  have ha2_z : ∀ u < env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u) 1 env.mm.w
      ((Memory.spec 0).clientState _ (setActBinsProg env.scan)).mem = 0 := fun u hu => by
    dsimp only [MinimapBaseSubEnv.mm] at *
    exact (hd2 _ _ (Or.inl (by wram_omega))).trans (ha1 u hu)
  have hs := setActBallsProg_ft (hfr2.symm ▸ hfr1.symm ▸ hv.toScanValid) hwf2 hsub helem2 ha2_z
  obtain ⟨_, _, _, hwf3, hfr3, _, hd3⟩ := framedTriple_iff_realization.mp hs
  have helem3 : ElemTabRep env.scan.elem
      ((Memory.spec 0).clientState _ (setActBallsProg (env.scan, subIdx))).mem :=
    preserve_elem_ctx hv helem2 fun o w _ da _ => by
      dsimp only [MinimapBaseSubEnv.mm] at *
      exact hd3 o w (by wram_omega)
  exact ⟨hwf1, hfr1, hwf2, hfr2.trans hfr1, helem2, ha2_z, hwf3, hfr3.trans (hfr2.trans hfr1),
    helem3⟩

private theorem realizes_initSubRowStep :
    Realizes .exact initSubRowStepProg WordEncoding.encode WordEncoding.encode
      InitSubRowStepPre (fun _ _ => 0) := by
  realize [realizes_matchRoundLoop, realizes_clearSubAct, realizes_setActBins,
    realizes_setActBalls, realizes_runRoundLoop]
  all_goals
    clear hwords
    rcases d with ⟨env, subIdx⟩
    obtain ⟨X, hew, hv, hwf, helem, hsub⟩ := h
    subst hew
    have := hv.two_mul_nLeaf_le_uLeaf
    have := hv.nLeaf_pos
    obtain ⟨hwf1, hfr1, hwf2, hfr2, helem2, ha2_z, _, hfr3, _⟩ :=
      scanSetup_wf_elem hv hwf hsub helem
    have := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv.uLeaf_add_nLeaf_lt_pow
    have := hv.chooseUn_lt_pow_w
    dsimp only [MinimapBaseSubEnv.mm] at *
    first
      | exact ⟨X, rfl, hv.toScanValid, hwf, hsub⟩
      | exact ⟨X, rfl, hfr1.symm ▸ hv.toScanValid, hwf1⟩
      | exact ⟨X, rfl, hfr2.symm ▸ hv.toScanValid, hwf2, hsub, helem2, ha2_z⟩
      | exact iterationSafe_succ (Inv := fun _ t => env.Valid X t.frontier) (hfr3.symm ▸ hv)
          fun k hk t hvt => ⟨⟨X, rfl, hvt, hsub, hk⟩, by
            dsimp only [runRoundStepProg]
            split_ifs
            all_goals simp only [StateTransitionSpec.clientResult_bind,
              StateTransitionSpec.clientResult_pure],
            frontier_runRoundStep.symm ▸ hvt⟩
      | exact False.elim (by omega)
      | wram_omega

private theorem memoryCost_initSubRowStep_pos (x : MinimapBaseSubEnv × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (initSubRowStepProg x) s := by
  rcases x with ⟨env, subIdx⟩
  dsimp only [initSubRowStepProg]
  split_ifs with h0
  · have := memoryCost_matchRoundStep_pos (env, subIdx, 0) 0 s
    prog_cost [matchRoundLoopProg, iterate]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have := memoryCost_runRoundStep_pos ((env, subIdx), 0)
      ((Memory.spec 0).clientState ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (clearSubActProg (env.scan, subIdx)))
        (setActBinsProg env.scan)) (setActBallsProg (env.scan, subIdx)))
    prog_cost [runRoundLoopProg, hk, iterate]

private def initSubTabLoopProg : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, st₀), fuel) => iterate initSubRowStepProg env fuel st₀

private theorem realizes_initSubTabLoop :
    Realizes .exact initSubTabLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((env, st₀), fuel) s =>
        iterationSafe initSubRowStepProg InitSubRowStepPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_initSubRowStep
    memoryCost_initSubRowStep_pos

private theorem initSubRowStepProg_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : SchemeRep env scheme s.mem) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    Memory.FramedTriple env.mm.w s (initSubRowStepProg (env, subIdx))
      (8 * env.mm.uLeaf + 10 * env.mm.nLeaf +
        ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 12 * env.mm.nLeaf) *
          env.mm.uLeaf)
      env.writeRegion fun res s' =>
      res = subIdx + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s'.mem =
          if hu : u ∈ S.val then
            1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
              env.mm.nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val
          else 0) ∧
      RowDisjFrom env subIdx s s' := by
  intro si S
  have hscan_reg : env.scan.writeRegion ⊆ env.writeRegion := Set.Ico_subset_Ico_right
    (Nat.add_le_add_left (BitPackedArray.packedWords_mono
      (le_max_left env.scan.writeEndBit env.bufEndBit) le_rfl) _)
  obtain ⟨_, t1, _, _, hft1, _, hwf1, hfr1, hs1, ha1, hd1⟩ :=
    ((clearSubActProg_ft hv.toScanValid hwf hsub).weaken hscan_reg fun _ _ h _ => h).exists_eq
  have hv1 : env.Valid X t1.frontier := hfr1.symm ▸ hv
  obtain ⟨_, t2, _, _, hft2, _, hwf2, hfr2, hb2, hd2⟩ :=
    ((setActBinsProg_ft hv1.toScanValid hwf1).weaken hscan_reg fun _ _ h _ => h).exists_eq
  have hv2 : env.Valid X t2.frontier := hfr2.symm ▸ hv1
  have hd12 : RowDisjFrom env subIdx s t2 := fun o w ds da _ => by
    dsimp only [MinimapBaseSubEnv.mm] at *
    exact (hd2 o w (by wram_omega)).trans (hd1 o w ds (by wram_omega))
  have hctx2 := runRound_preserve_ctx hv hsub helem hsch hd12
  have ha2_z : ∀ u < env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u) 1 env.mm.w t2.mem = 0 := fun u hu => by
    dsimp only [MinimapBaseSubEnv.mm] at *
    exact (hd2 _ _ (Or.inl (by wram_omega))).trans (ha1 u hu)
  obtain ⟨_, t3, _, _, hft3, _, hwf3, hfr3, ha3, hd3⟩ :=
    ((setActBallsProg_ft hv2.toScanValid hwf2 hsub hctx2.1 ha2_z).weaken
      hscan_reg fun _ _ h _ => h).exists_eq
  have hv3 : env.Valid X t3.frontier := hfr3.symm ▸ hv2
  have hd13 : RowDisjFrom env subIdx s t3 := fun o w ds da db => by
    dsimp only [MinimapBaseSubEnv.mm] at *
    exact (hd3 o w (by wram_omega)).trans (hd12 o w ds da db)
  have hctx3 := runRound_preserve_ctx hv hsub helem hsch hd13
  have hb3 : ∀ b : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w t3.mem = 1 :=
    fun b => by
      dsimp only [MinimapBaseSubEnv.mm] at *
      exact (hd3 _ _ (Or.inr (by wram_omega))).trans (hb2 b.val b.isLt)
  have hsub3 : ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.mm.subTabOff +
      (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits) env.mm.subEntryBits env.mm.w
      t3.mem = 0 := fun u => by
    have hu := subTab_disj_act hv hsub u
    dsimp only [MinimapBaseSubEnv.mm] at *
    rw [hd3 _ _ (by wram_omega), hd2 _ _ (by wram_omega)]
    exact hs1 u.val u.isLt
  obtain ⟨_, t4, _, _, hft4, _, hwf4, hfr4, hsub4, hd4⟩ :=
    (runRoundLoopProg_ft hv3 hwf3 hsub hctx3.1 hctx3.2 ha3 hb3 hsub3).2.exists_eq
  have hu0 : env.mm.uLeaf ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (Nat.mul_pos (by decide) hv.nLeaf_pos) hv.two_mul_nLeaf_le_uLeaf)
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.chooseUn] at hft4
  unfold initSubRowStepProg
  dsimp only
  rw [ite_eq_right hu0, show 8 * env.mm.uLeaf + 10 * env.mm.nLeaf +
      ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 12 * env.mm.nLeaf) *
        env.mm.uLeaf =
      8 * env.scan.elem.base.ctx.env.uLeaf + 10 * env.scan.elem.base.ctx.env.nLeaf +
        ((4 * (env.scan.elem.base.ctx.env.uLeaf + env.scan.elem.base.ctx.env.nLeaf) + 16) *
          env.scan.elem.base.ctx.env.nLeaf + 12 * env.scan.elem.base.ctx.env.nLeaf) *
          env.scan.elem.base.ctx.env.uLeaf from rfl]
  framed_walk
  exact ⟨rfl, hwf4, hfr4.trans (hfr3.trans (hfr2.trans hfr1)), hsub4, fun o w ds da db =>
    (hd4 o w ds da db).trans (hd13 o w ds da db)⟩

private abbrev AllRowsDisjFrom (env : MinimapBaseSubEnv) (s t : Memory.State) : Prop :=
  ∀ off width,
    (off + width ≤ env.mm.subTabOff ∨ mmLookupEndOff env.mm ≤ off) →
    (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem

private theorem fin_val_lt_chooseUn {X fr : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr)
    (si : Fin (env.mm.uLeaf.choose env.mm.nLeaf)) : si.val < env.chooseUn := by
  dsimp only [MinimapBaseSubEnv.chooseUn]
  rw [hv.chooseUn_eq]
  exact si.isLt

private theorem initSubTabLoopProg_ft {X : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (helem : ElemTabRep env.scan.elem s.mem) (hsch : SchemeRep env scheme s.mem) :
    Memory.FramedTriple env.mm.w s (initSubTabLoopProg ((env, 0), env.chooseUn))
      ((8 * env.mm.uLeaf + 10 * env.mm.nLeaf +
        ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 12 * env.mm.nLeaf) *
          env.mm.uLeaf) * env.chooseUn)
      env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ (si : Fin (env.mm.uLeaf.choose env.mm.nLeaf)) (u : Fin env.mm.uLeaf),
        let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
        readBitsAt env.mm.streamBase (env.mm.subTabOff + (si.val * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s'.mem =
          if hu : u ∈ S.val then
            1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
              env.mm.nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val
          else 0) ∧
      AllRowsDisjFrom env s s' := by
  dsimp only [initSubTabLoopProg]
  exact (Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := initSubRowStepProg)
    (safe := InitSubRowStepPre) (d := env) (n := env.chooseUn) (a₀ := 0)
    (c := 8 * env.mm.uLeaf + 10 * env.mm.nLeaf + ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) *
      env.mm.nLeaf + 12 * env.mm.nLeaf) * env.mm.uLeaf) (S := env.writeRegion)
    (fun k subIdx t => subIdx = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ (si : Fin (env.mm.uLeaf.choose env.mm.nLeaf)), si.val < k → ∀ u : Fin env.mm.uLeaf,
        let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
        readBitsAt env.mm.streamBase (env.mm.subTabOff + (si.val * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w t.mem =
          if hu : u ∈ S.val then 1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
            env.mm.nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val
          else 0) ∧ AllRowsDisjFrom env s t)
    ⟨rfl, hwf, rfl, fun si h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
    (fun k hk subIdx t ⟨hsi, hwft, hfrt, hsubt, hdisjt⟩ _ => by
      subst subIdx
      have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
      dsimp only [AllRowsDisjFrom, RowDisjFrom, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
      have hlo : env.scan.elem.base.ctx.env.mmTabBitOff ≤ env.scan.elem.base.ctx.env.subTabOff := by
        rw [hv.subTabOff_eq]
        exact Nat.le_add_right _ _
      have hlook : mmLookupEndOff env.scan.elem.base.ctx.env ≤
          mmTablesEndOff env.scan.elem.base.ctx.env env.scan.elem.base.ctx.layout := by wram_omega
      have helem_t := preserve_elem_ctx hv helem fun o w dt da db =>
        hdisjt o w (dt.imp (fun h => h.trans hlo) (fun h => hlook.trans h)) da db
      have hsch_t := preserve_scheme hv hsch fun o w dt _ _ da db =>
        hdisjt o w (dt.imp (fun h => h.trans hlo) (fun h => hlook.trans h)) da db
      refine ⟨⟨X, rfl, hv_t, hwft, helem_t, hk⟩,
        (initSubRowStepProg_ft hv_t hwft hk helem_t hsch_t).mono le_rfl
          fun _ t' ⟨hr', hwft', hfrt', hrow', hdt'⟩ => ⟨hr', hwft', hfrt'.trans hfrt,
            fun si hsi u => ?_, fun o w ds da db => ?_⟩⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hsi) with heq | hlt
        · rw [(Fin.ext heq : si = ⟨k, hv.chooseUn_eq ▸ hk⟩)]
          exact hrow' u
        · have h1 := StrideOmega.mul_add_le_of_lt (s := env.scan.elem.base.ctx.env.uLeaf) hlt
          have h2 := StrideOmega.mul_add_le_of_lt (s := env.scan.elem.base.ctx.env.subEntryBits)
            (show si.val * env.scan.elem.base.ctx.env.uLeaf + u.val <
              k * env.scan.elem.base.ctx.env.uLeaf by omega)
          have htab := subTab_entry_in_tables hv (fin_val_lt_chooseUn hv si) u.isLt
          have ⟨hda, hdb⟩ := And.intro hv.tables_act_disjoint hv.tables_buf_disjoint
          dsimp only [RowDisjFrom, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
          rw [hdt' _ _ (Or.inl (by omega)) (by wram_omega) (by wram_omega)]
          exact hsubt si hlt u
      · have hkl : (k + 1) * env.scan.elem.base.ctx.env.uLeaf *
            env.scan.elem.base.ctx.env.subEntryBits ≤
            (env.scan.elem.base.ctx.env.uLeaf.choose env.scan.elem.base.ctx.env.nLeaf) *
              env.scan.elem.base.ctx.env.uLeaf * env.scan.elem.base.ctx.env.subEntryBits := by
          simpa only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] using StrideOmega.mul_add_le_of_lt
            (s := env.scan.elem.base.ctx.env.uLeaf * env.scan.elem.base.ctx.env.subEntryBits)
            (hv.chooseUn_eq ▸ hk)
        have hsub_eq' := hv.subTabOff_eq
        dsimp only [RowDisjFrom, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, mmLookupEndOff] at *
        rw [← hsub_eq'] at ds hdisjt
        exact (hdt' o w (by omega) da db).trans (hdisjt o w ds da db))
    (fun _ t ⟨_, hwft, hfrt, hsubt, hdisjt⟩ _ =>
      ⟨hwft, hfrt, fun si u => hsubt si (fin_val_lt_chooseUn hv si) u, hdisjt⟩)).2

/-! ### 4. Top-level base subtables initialization (`initBaseSubtablesGenProg`) -/

/-- Worst-case deterministic memory cost upper bound for `initBaseSubtablesGenProg`. -/
@[expose] def initBaseSubtablesCost (uLeaf nLeaf chooseUn : ℕ) : ℕ :=
  initPowKCost nLeaf + initChooseCost uLeaf nLeaf + initElemCost uLeaf chooseUn +
    (8 * uLeaf + 10 * nLeaf +
      ((4 * (uLeaf + nLeaf) + 16) * nLeaf + 12 * nLeaf) * uLeaf) * chooseUn

/-- Word-RAM program initializing `powK`, persistent `chooseTab`, scratch `elemTab`, and lookup
`subTab`. -/
def initBaseSubtablesGenProg (env : MinimapBaseSubEnv) : Memory.Prog Unit := do
  initPowKProg env.scan.elem.base
  initChooseProg env.scan.elem.base
  initElemProg env.scan.elem
  let _ ← initSubTabLoopProg ((env, 0), env.chooseUn)
  pure ()

/-- Safety precondition for `initBaseSubtablesGenProg` at machine word width `w`. -/
@[expose] def InitBaseSubtablesPre (w : ℕ) (env : MinimapBaseSubEnv) (s : Memory.State) : Prop :=
  ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s

private theorem iterate_succ_preserve {δ : Type} {body : δ × ℕ → Memory.Prog ℕ} {d : δ}
    {P : Memory.State → Prop} {N : ℕ}
    (hres : ∀ k u, (Memory.spec 0).clientResult u (body (d, k)) = k + 1)
    (hp : ∀ k u, k < N → P u → P ((Memory.spec 0).clientState u (body (d, k)))) :
    ∀ m a₀ u, a₀ + m ≤ N → P u → P ((Memory.spec 0).clientState u (iterate body d m a₀)) := by
  intro m
  induction m with
  | zero =>
    intro a₀ u _ hu
    rw [iterate, StateTransitionSpec.clientState_pure]
    exact hu
  | succ m ih =>
    intro a₀ u hle hu
    rw [iterate, StateTransitionSpec.clientState_bind, hres]
    exact ih (a₀ + 1) ((Memory.spec 0).clientState u (body (d, a₀))) (by omega)
      (hp a₀ u (by omega) hu)

private theorem clientState_runRoundStep_wf_elem {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn) :
    ∀ roundIdx u, roundIdx < env.mm.uLeaf →
      (u.frontier = s.frontier ∧ Memory.WellFormed env.mm.w u ∧ ElemTabRep env.scan.elem u.mem) →
      let t := (Memory.spec 0).clientState u (runRoundStepProg ((env, subIdx), roundIdx))
      t.frontier = s.frontier ∧ Memory.WellFormed env.mm.w t ∧ ElemTabRep env.scan.elem t.mem := by
  intro roundIdx u hrnd ⟨hfu, hwu, heu⟩
  refine ⟨frontier_runRoundStep.trans hfu, ?_⟩
  dsimp only [runRoundStepProg]
  have hn0 : env.mm.nLeaf ≠ 0 := by
    have := hv.nLeaf_pos
    dsimp only [MinimapBaseSubEnv.mm] at *
    omega
  rw [ite_eq_right hn0, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  have hm := iterate_succ_preserve (d := (env, subIdx, roundIdx)) (N := env.mm.nLeaf)
    (P := fun t => t.frontier = s.frontier ∧ Memory.WellFormed env.mm.w t ∧
      ElemTabRep env.scan.elem t.mem)
    (fun k t => clientResult_matchRoundStep _ k t)
    (fun k t hk ⟨hft, hwt, het⟩ =>
      ⟨frontier_matchRoundStep.trans hft,
        clientState_matchRoundStep_wf_elem (hft.symm ▸ hv) hwt hsub hk het⟩)
    env.mm.nLeaf 0 u (by omega) ⟨hfu, hwu, heu⟩
  have hc := iterate_succ_preserve (d := (env, subIdx)) (N := env.mm.nLeaf)
    (P := fun t => t.frontier = s.frontier ∧ Memory.WellFormed env.mm.w t ∧
      ElemTabRep env.scan.elem t.mem)
    (fun k t => clientResult_commitRoundStep _ k t)
    (fun k t _ ⟨hft, hwt, het⟩ =>
      ⟨frontier_commitRoundStep.trans hft,
        clientState_commitRoundStep_wf_elem (hft.symm ▸ hv) hwt het⟩)
    env.mm.nLeaf 0 _ (by omega) hm
  exact ⟨hc.2.1, hc.2.2⟩

private theorem clientState_initSubRowStep_wf_elem {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem) :
    let t := (Memory.spec 0).clientState s (initSubRowStepProg (env, subIdx))
    t.frontier = s.frontier ∧ Memory.WellFormed env.mm.w t ∧ ElemTabRep env.scan.elem t.mem := by
  dsimp only [initSubRowStepProg]
  have hu0 : env.mm.uLeaf ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (Nat.mul_pos (by decide) hv.nLeaf_pos) hv.two_mul_nLeaf_le_uLeaf)
  rw [ite_eq_right hu0]
  obtain ⟨_, _, _, _, _, _, hwf3, hfr3, helem3⟩ := scanSetup_wf_elem hv hwf hsub helem
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientState_pure]
  exact iterate_succ_preserve (d := (env, subIdx)) (N := env.mm.uLeaf)
    (P := fun t => t.frontier = s.frontier ∧ Memory.WellFormed env.mm.w t ∧
      ElemTabRep env.scan.elem t.mem)
    (fun k t => by
      dsimp only [runRoundStepProg]
      split_ifs
      all_goals simp only [StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_pure])
    (clientState_runRoundStep_wf_elem hv hsub)
    env.mm.uLeaf 0 _ (by omega) ⟨hfr3, hwf3, helem3⟩

private theorem clientResult_initSubRowStep (env : MinimapBaseSubEnv) (k : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (initSubRowStepProg (env, k)) = k + 1 := by
  dsimp only [initSubRowStepProg]
  split_ifs
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  · repeat rw [StateTransitionSpec.clientResult_bind]
    exact StateTransitionSpec.clientResult_pure _ _

/-- Uniform `Realizes .exact` certificate for `initBaseSubtablesGenProg`. -/
theorem realizes_initBaseSubtablesGen :
    Realizes .exact initBaseSubtablesGenProg WordEncoding.encode WordEncoding.encode
      InitBaseSubtablesPre (fun _ _ => 0) := by
  realize [realizes_initPowK, realizes_initChoose, realizes_initElem, realizes_initSubTabLoop]
  all_goals
    clear hwords
    obtain ⟨X, hew, hv, hwf⟩ := h
    subst hew
    have hp := initPowKProg_framedTriple hv.toInitValid hwf
    obtain ⟨_, _, _, hwf1, hfr1, _⟩ := framedTriple_iff_realization.mp hp
    have hc := initChooseProg_framedTriple (hfr1.symm ▸ hv.toInitValid) hwf1
    obtain ⟨_, _, _, hwf2, hfr2, hch2, _⟩ := framedTriple_iff_realization.mp hc
    have hel := initElemProg_framedTriple (hfr2.symm ▸ hfr1.symm ▸ hv.toElemValid) hwf2 hch2
    obtain ⟨_, _, _, hwf3, hfr3, _, helem3, _⟩ := framedTriple_iff_realization.mp hel
    have hfr123 : ((Memory.spec 0).clientState _ (initElemProg d.scan.elem)).frontier =
        s.frontier := hfr3.trans (hfr2.trans hfr1)
    first
      | exact ⟨X, rfl, hv.toInitValid, hwf⟩
      | exact ⟨X, rfl, hfr1.symm ▸ hv.toInitValid, hwf1⟩
      | exact ⟨X, rfl, hfr2.symm ▸ hfr1.symm ▸ hv.toElemValid, hwf2, hch2⟩
      | exact iterationSafe_succ
          (Inv := fun _ t =>
            d.Valid X t.frontier ∧ Memory.WellFormed d.mm.w t ∧ ElemTabRep d.scan.elem t.mem)
          ⟨hfr123.symm ▸ hv, hwf3, helem3⟩ fun k hk t ⟨hvt, hwft, helemt⟩ =>
          ⟨⟨X, rfl, hvt, hwft, helemt, hk⟩, clientResult_initSubRowStep _ _ _,
            (clientState_initSubRowStep_wf_elem hvt hwft hk helemt).1.symm ▸ hvt,
            (clientState_initSubRowStep_wf_elem hvt hwft hk helemt).2.1,
            (clientState_initSubRowStep_wf_elem hvt hwft hk helemt).2.2⟩

private theorem subTab_row_preserve {X : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : SchemeRep env scheme s.mem)
    (hpow : ∀ r ≤ env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.mm.mmTabBitOff + r * env.mm.hdrBits) env.mm.hdrBits
        env.mm.w s.mem = env.mm.spillRadix ^ r)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (hdisj : AllRowsDisjFrom env s t) :
    ElemTabRep env.scan.elem t.mem ∧ SchemeRep env scheme t.mem ∧
    (∀ r ≤ env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.mm.mmTabBitOff + r * env.mm.hdrBits) env.mm.hdrBits
        env.mm.w t.mem = env.mm.spillRadix ^ r) ∧
    ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff t.mem := by
  have hd_t := hv.tables_act_disjoint
  have hd_b := hv.tables_buf_disjoint
  have hc_t := hv.tables_choose_disjoint
  have hc_a := hv.choose_act_disjoint
  have hc_b := hv.choose_buf_disjoint
  have hsub_eq := hv.subTabOff_eq
  have hsub_end := mmSubTabOff_le_tablesEndOff env
  dsimp only [AllRowsDisjFrom, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  have hlo : env.scan.elem.base.ctx.env.mmTabBitOff ≤ env.scan.elem.base.ctx.env.subTabOff := by
    rw [hsub_eq]
    dsimp only [mmSubTabOff]
    omega
  have hlook : mmLookupEndOff env.scan.elem.base.ctx.env ≤
      mmTablesEndOff env.scan.elem.base.ctx.env env.scan.elem.base.ctx.layout := by
    wram_omega
  have hsub_disj : ∀ o w, (o + w ≤ env.scan.elem.base.ctx.env.mmTabBitOff ∨
        mmTablesEndOff env.scan.elem.base.ctx.env env.scan.elem.base.ctx.layout ≤ o) →
      (o + w ≤ env.actOff ∨ env.scan.actEndBit ≤ o) →
      (o + w ≤ env.bufOff ∨ env.bufEndBit ≤ o) →
      readBitsAt env.scan.elem.base.ctx.env.streamBase o w env.scan.elem.base.ctx.env.w t.mem =
        readBitsAt env.scan.elem.base.ctx.env.streamBase o w
          env.scan.elem.base.ctx.env.w s.mem := fun o w dt da db =>
    hdisj o w (by omega) da db
  refine ⟨preserve_elem_ctx hv helem hsub_disj,
    preserve_scheme hv hsch fun o w dt _ _ da db => hsub_disj o w dt da db, fun r hr => ?_,
    ⟨fun m hm j hj => ?_⟩⟩
  · have hm := StrideOmega.mul_add_le_of_lt (s := env.scan.elem.base.ctx.env.hdrBits)
      (show r < env.scan.elem.base.ctx.env.nLeaf + 1 by omega)
    have hsub_off : env.scan.elem.base.ctx.env.mmTabBitOff +
        (env.scan.elem.base.ctx.env.nLeaf + 1) * env.scan.elem.base.ctx.env.hdrBits =
        env.scan.elem.base.ctx.env.subTabOff := hsub_eq.symm
    rw [hdisj _ _ (by omega) (by wram_omega) (by wram_omega)]
    exact hpow r hr
  · have hmul1 := StrideOmega.mul_add_le_of_lt (s := env.scan.elem.base.ctx.env.nLeaf + 1)
      (show m < env.scan.elem.base.ctx.env.uLeaf + 1 by omega)
    have hmul2 : m * (env.scan.elem.base.ctx.env.nLeaf + 1) + j <
        (env.scan.elem.base.ctx.env.uLeaf + 1) * (env.scan.elem.base.ctx.env.nLeaf + 1) := by
      omega
    have hmul3 := StrideOmega.mul_add_le_of_lt (s := env.scan.elem.base.ctx.layout.subBits) hmul2
    rw [hdisj _ _ (by wram_omega) (by wram_omega) (by wram_omega)]
    exact hch.choose_eq m hm j hj

private theorem preserve_pow_disjoint {X fr hiBound lo hi : ℕ} {env : MinimapBaseSubEnv}
    {s t : Memory.State} (hv : env.Valid X fr)
    (hbound : env.mm.subTabOff ≤ hiBound)
    (hdisj : BitPackedArray.DisjointIntervals env.mm.mmTabBitOff hiBound lo hi)
    (hd : ∀ off width, (off + width ≤ lo ∨ hi ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem)
    (hpow : ∀ r ≤ env.mm.nLeaf, readBitsAt env.mm.streamBase
      (env.mm.mmTabBitOff + r * env.mm.hdrBits) env.mm.hdrBits env.mm.w s.mem =
      env.mm.spillRadix ^ r) :
    ∀ r ≤ env.mm.nLeaf, readBitsAt env.mm.streamBase
      (env.mm.mmTabBitOff + r * env.mm.hdrBits) env.mm.hdrBits env.mm.w t.mem =
      env.mm.spillRadix ^ r := fun r hr => by
  have hm := StrideOmega.mul_add_le_of_lt (s := env.mm.hdrBits)
    (show r < env.mm.nLeaf + 1 by omega)
  have hsub_off : env.mm.mmTabBitOff + (env.mm.nLeaf + 1) * env.mm.hdrBits =
      env.mm.subTabOff := hv.subTabOff_eq.symm
  have hsub_eq' := hv.subTabOff_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [hd _ _ (by wram_omega)]
  exact hpow r hr

/-- `Memory.FramedTriple` specification for `initBaseSubtablesGenProg`, establishing
`MinimapTablesRep`, `ChooseTabRep`, `ElemTabRep`, and `schemeSlice` preservation within
`initBaseSubtablesCost` and `env.writeRegion`. -/
theorem initBaseSubtablesGenProg_ft {X : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem) :
    Memory.FramedTriple env.mm.w s (initBaseSubtablesGenProg env)
      (initBaseSubtablesCost env.mm.uLeaf env.mm.nLeaf env.chooseUn) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      MinimapTablesRep env.mm X scheme s'.mem ∧
      ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s'.mem ∧
      ElemTabRep env.scan.elem s'.mem ∧
      (∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
        (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
        (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s'.mem) := by
  have hreg1 : env.scan.elem.base.writeRegion ⊆ env.writeRegion := by
    have h1 : env.scan.elem.base.writeEndBit ≤ env.writeEndBit := by
      wram_omega [le_max_left env.scan.elem.base.writeEndBit env.scan.elem.elemEndBit,
        le_max_left env.scan.elem.writeEndBit env.scan.actEndBit,
        le_max_left env.scan.writeEndBit env.bufEndBit]
    exact Set.Ico_subset_Ico_right
      (Nat.add_le_add_left (BitPackedArray.packedWords_mono h1 le_rfl) _)
  have hreg2 : env.scan.elem.writeRegion ⊆ env.writeRegion := by
    have h2 : env.scan.elem.writeEndBit ≤ env.writeEndBit := by
      wram_omega [le_max_left env.scan.elem.writeEndBit env.scan.actEndBit,
        le_max_left env.scan.writeEndBit env.bufEndBit]
    exact Set.Ico_subset_Ico_right
      (Nat.add_le_add_left (BitPackedArray.packedWords_mono h2 le_rfl) _)
  obtain ⟨_, t1, _, _, hft1, _, hwf1, hfr1, hpow1, hd1⟩ :=
    ((initPowKProg_framedTriple hv.toInitValid hwf).weaken hreg1 fun _ _ h _ => h).exists_eq
  have hv1 : env.Valid X t1.frontier := hfr1.symm ▸ hv
  obtain ⟨_, t2, _, _, hft2, _, hwf2, hfr2, hch2, hd2⟩ :=
    ((initChooseProg_framedTriple hv1.toInitValid hwf1).weaken hreg1 fun _ _ h _ => h).exists_eq
  have hv2 : env.Valid X t2.frontier := hfr2.symm ▸ hv1
  have hpow2 := preserve_pow_disjoint hv (hv.subTabOff_eq ▸ mmSubTabOff_le_tablesEndOff env)
    hv.tables_choose_disjoint hd2 hpow1
  obtain ⟨_, t3, _, _, hft3, _, hwf3, hfr3, hch3, helem3, hd3⟩ :=
    ((initElemProg_framedTriple hv2.toElemValid hwf2 hch2).weaken hreg2
      fun _ _ h _ => h).exists_eq
  have hv3 : env.Valid X t3.frontier := hfr3.symm ▸ hv2
  have hpow3 := preserve_pow_disjoint hv hv.subTabOff_eq.le hv.pow_elem_disjoint hd3 hpow2
  have hsch3 : SchemeRep env scheme t3.mem := preserve_scheme hv hsch fun o w dt dc de _ _ => by
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    exact (hd3 o w de).trans ((hd2 o w dc).trans (hd1 o w (by
      have := mmSubTabOff_le_tablesEndOff env
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
      omega)))
  obtain ⟨_, t4, _, _, hft4, _, hwf4, hfr4, hsub4, hd4⟩ :=
    (initSubTabLoopProg_ft hv3 hwf3 helem3 hsch3).exists_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.chooseUn] at hft4
  rw [show initBaseSubtablesCost env.mm.uLeaf env.mm.nLeaf env.chooseUn =
      initBaseSubtablesCost env.scan.elem.base.ctx.env.uLeaf env.scan.elem.base.ctx.env.nLeaf
        env.scan.elem.base.chooseUn from rfl]
  unfold initBaseSubtablesGenProg initBaseSubtablesCost
  framed_walk
  have hctx4 := subTab_row_preserve hv3 helem3 hsch3 hpow3 hch3 hd4
  exact ⟨hwf4, hfr4.trans (hfr3.trans (hfr2.trans hfr1)),
    ⟨⟨hv.nLeaf_pos, hv.nLeaf_le_uLeaf, hv.spillRadix_eq, hv.spillRadix_pos, hv.hdrUniv_le_pow,
      hv.hdrBits_le_w, hv.subEntryBits_le_w, hv.subTabOff_eq⟩, hctx4.2.2.1, hsub4⟩,
    hctx4.2.2.2, hctx4.1, hctx4.2.1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
