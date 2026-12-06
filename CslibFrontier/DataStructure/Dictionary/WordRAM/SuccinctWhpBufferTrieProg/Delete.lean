/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Rt
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Helpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Tables
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Walk
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame

/-!
# In-Place `bufDeleteRtProg` and `bufDeleteGenProg` Subroutines

Certified `O_c(1)` `bufDelete` clearing `nodeActive leaf := 0` while preserving `rt.metaSet`
framing, opposite-buffer representations, and `BufEpFrame`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufDeleteRtProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufDeleteGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufDeleteRt`,
  `bufDeleteRtProg_spec`, `bufDeleteRtProg_framedTriple`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufDeleteGen`,
  `realizes_bufDeleteGen`, `bufDeleteGenProg_spec`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- `BufRt` leaf helper for `bufDelete`: clears `nodeActive leaf := 0` if currently active. -/
@[irreducible] private def bufDeleteLeafRtProg (d : BufRt × ℕ) : Memory.Prog Unit := do
  let rt := d.1
  let idxLI ← pure (4 * d.2 + 2)
  let id1 ← readPackedGenProg (((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxLI)
  if id1 = 0 then
    pure ()
  else
    let idxAct ← pure (4 * d.2 + 3)
    let act ← readPackedGenProg (((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxAct)
    if act = 0 then
      pure ()
    else
      let zero_v ← pure 0
      writePackedGenProg ((((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxAct), zero_v)

private theorem realizesBounded_bufDeleteLeafRt :
    RealizesBounded .exact bufDeleteLeafRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => d.1.Valid w ∧ d.2 < d.1.maxNodes)
      (fun _ _ => 0) := by
  unfold bufDeleteLeafRtProg
  have hrp := realizesBounded_readPackedGen
  have hwp := realizesBounded_writePackedGen
  realize
  all_goals
    rcases d with ⟨rt, leaf⟩
    obtain ⟨hv, hleaf⟩ := h
    have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
    simp only [hcs] at *
    first
    | exact (rt_meta_slot_safe hv (by omega)).1
    | exact (rt_meta_slot_safe hv (by omega)).2

private theorem rwConfined_bufDeleteLeafRt {w leaf : ℕ} {rt : BufRt} {s : Memory.State}
    (hv : rt.Valid w) (hleaf : leaf < rt.maxNodes) :
    Memory.RWConfined rt.metaSet rt.metaSet s (bufDeleteLeafRtProg (rt, leaf)) := by
  have hw := hv.hw_pos
  unfold bufDeleteLeafRtProg
  exact rwConfined_readPackedGen_bind hw (show 4 * leaf + 2 < 6 * rt.maxNodes by omega)
      Set.Subset.rfl
    (Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) fun _ =>
      rwConfined_readPackedGen_bind hw (show 4 * leaf + 3 < 6 * rt.maxNodes by omega)
          Set.Subset.rfl
        (Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) fun _ =>
          rwConfined_writePackedGen hw (show 4 * leaf + 3 < 6 * rt.maxNodes by omega)
            Set.Subset.rfl Set.Subset.rfl))

/-- In-place `bufDelete` (`d = (rt, rKey)`). -/
@[irreducible] def bufDeleteRtProg : BufRt × ℕ → Memory.Prog Unit
  | (rt, rKey) => do
    let one_v ← pure 1
    let zero_v ← pure 0
    let wres ← bufWalkLoopGenProg ((rt, (one_v, (zero_v, rKey))), rt.cTab)
    let (alive, leafRest) := wres
    if alive = 0 then
      pure ()
    else
      bufDeleteLeafRtProg (rt, leafRest.1)

theorem realizesBounded_bufDeleteRt :
    RealizesBounded .exact bufDeleteRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := Unit))
      BufRtReadPre
      (fun _ _ => 0) := by
  unfold bufDeleteRtProg
  simp only [pure_bind]
  exact realizesBounded_bufWalkLoop_root_bind (fun _ i => i.elim0)
    realizesBounded_bufDeleteLeafRt (fun hv hrep _ hlf_lt => ⟨hv, hlf_lt.trans_le hrep.1⟩)

theorem bufDeleteRtProg_spec {w rKey : ℕ} {rt : BufRt}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (hvb : ValidBufTrie rt.cTab rt.bChar tr mapFn) :
    let prog := bufDeleteRtProg (rt, rKey)
    let s' := (Memory.spec 0).clientState s prog
    let tr' := bufDelete rt.cTab rt.bChar tr rKey
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 2 * rt.cTab + 8 ∧
    ValidProg w rt.endAddr s prog ∧
    rt.MemRep tr' s'.mem ∧
    Memory.RWConfined (rt.childSet ∪ rt.metaSet) rt.metaSet s prog := by
  obtain rfl := hv.hwEq
  have hw := hv.hw_pos
  have hgk := hv.hgBits
  obtain ⟨hnone, hsome⟩ :=
    bufWalkLoop_root_bind_spec (rKey := rKey) () bufDeleteLeafRtProg hv hrep hvb
  have hm_seg := hv.meta_seg_le_end
  have hrep' := hrep
  obtain ⟨hna, hia, -, -, -, hpar, hlf, hit⟩ := hrep'
  dsimp only
  unfold bufDeleteRtProg bufDeleteLeafRtProg
  unfold bufDeleteLeafRtProg at hnone hsome
  simp only [pure_bind] at hnone hsome ⊢
  rcases hwk : bufWalk rt.bChar tr.trieChild rKey rt.cTab 0 0 with _ | leaf
  · obtain ⟨hst, -, hmc, hvp, hrw⟩ := hnone hwk
    rw [bufDelete, hwk, hst]
    exact ⟨rfl, hmc.trans_le (Nat.le_add_right _ _), hvp, hrep,
      hrw.mono Set.subset_union_left (Set.empty_subset _)⟩
  · obtain ⟨hlf_lt, hst, -, hmc, hvp, hrw⟩ := hsome leaf hwk
    have hrw_leaf : Memory.RWConfined (rt.childSet ∪ rt.metaSet) rt.metaSet s
        (bufDeleteLeafRtProg (rt, leaf)) :=
      (rwConfined_bufDeleteLeafRt hv (hlf_lt.trans_le hna) (s := s)).mono
        Set.subset_union_right Set.Subset.rfl
    unfold bufDeleteLeafRtProg at hrw_leaf
    simp only [pure_bind] at hrw_leaf
    have hrw_all := hrw (rt.childSet ∪ rt.metaSet) rt.metaSet Set.subset_union_left hrw_leaf
    have hidx2 : 4 * leaf + 2 < 6 * rt.maxNodes := by omega
    have hidx3 : 4 * leaf + 3 < 6 * rt.maxNodes := by omega
    obtain ⟨hli, hact⟩ := hlf leaf hlf_lt
    have hrd := CostBoundedStep.readPackedGen (F := rt.endAddr) (s := s) hw hidx2 hm_seg hli
    simp only [bufDelete, hwk]
    by_cases hli0 : tr.nodeLeafItem leaf = 0
    · rw [ite_eq_left (Or.inl hli0)]
      obtain ⟨hfr, hmc', hvp', hmem', _⟩ := CostBoundedStep.runSpec
        (.of_run hst rfl hmc hvp (hrd.bind (.if_pos hli0 (.pure s ())))) (C' := 2 * rt.cTab + 8)
        (by omega) (Q := fun _ => True) hrep True.intro
      exact ⟨hfr, hmc', hvp', hmem', hrw_all⟩
    · have hra := CostBoundedStep.readPackedGen (F := rt.endAddr) (s := s) hw hidx3 hm_seg
        (hact hli0)
      by_cases hact0 : tr.nodeActive leaf = 0
      · rw [ite_eq_left (Or.inr hact0)]
        obtain ⟨hfr, hmc', hvp', hmem', _⟩ := CostBoundedStep.runSpec (.of_run hst rfl hmc hvp
          (hrd.bind (.if_neg hli0 (hra.bind (.if_pos hact0 (.pure s ()))))))
          (C' := 2 * rt.cTab + 8) (by omega) (Q := fun _ => True) hrep True.intro
        exact ⟨hfr, hmc', hvp', hmem', hrw_all⟩
      · rw [ite_eq_right (not_or.mpr ⟨hli0, hact0⟩)]
        have hstep := CostBoundedStep.of_run hst rfl hmc hvp (hrd.bind (.if_neg hli0
          (hra.bind (.if_neg hact0 (.writePackedGen hw hgk hidx3 hm_seg)))))
        refine ⟨hstep.clientState_eq ▸ rfl, hstep.memoryCost_le.trans (by omega), hstep.validProg,
          ?_, hrw_all⟩
        rw [hstep.clientState_eq]
        clear hm_seg hrd hra hst hmc hvp hnone hsome hstep
        refine ((BufTables.of_rep hrep).writeMeta hv hidx3 (Nat.two_pow_pos _)).memRep
          (tr := { tr with nodeActive := Function.update tr.nodeActive leaf 0 }) hna hia
          (fun _ _ _ _ => rfl) (fun u hu1 hu => ?_) (fun u hu => ?_) hit
        · have := hpar u hu1 hu
          simp only [Function.update_apply]
          split_ifs <;> omega
        · have := hlf u hu
          simp only [Function.update_apply]
          split_ifs <;> omega

theorem bufDeleteRtProg_framedTriple {w rKey : ℕ} {rt : BufRt}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfr : rt.inFrontier s.frontier)
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (hvb : ValidBufTrie rt.cTab rt.bChar tr mapFn) :
    Memory.FramedTriple w s (bufDeleteRtProg (rt, rKey)) (2 * rt.cTab + 8) rt.metaSet fun _ s' =>
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      rt.MemRep (bufDelete rt.cTab rt.bChar tr rKey) s'.mem := by
  obtain ⟨hfr_eq, hmc, hvp, hrep', hrw⟩ := bufDeleteRtProg_spec hv hrep hvb (rKey := rKey)
  exact framedTriple_iff_realization.mpr
    ⟨hvp ⟨hwf, hfr⟩, hmc, hrw.modifies, hfr_eq, wellFormed_clientState hwf (hvp ⟨hwf, hfr⟩), hrep'⟩

/-- Parameter-free `bufDelete` (`d = (((cp, base), ep), rKey)`). -/
@[irreducible] def bufDeleteGenProg : ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (cp_base_ep, rKey) => do
    let rt ← mkBufRtGenProg cp_base_ep
    bufDeleteRtProg (rt, rKey)

theorem realizesBounded_bufDeleteGen :
    RealizesBounded .exact bufDeleteGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      BufReadGenPre
      (fun _ _ => 0) := by
  unfold bufDeleteGenProg
  exact realizesBounded_bufBindMkRt realizesBounded_bufDeleteRt

theorem realizes_bufDeleteGen :
    Realizes .exact bufDeleteGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      BufReadGenPre
      (fun _ _ => 0) :=
  realizesBounded_bufDeleteGen.toRealizes

theorem bufDeleteGenProg_spec {c U V w n_max base ep rKey : ℕ}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hrep : BufTrieMemRep base c U V w n_max ep tr s.mem)
    (hv : ValidBufTrie (cTabWhp c) (bCharWhp n_max) tr mapFn) :
    let prog := bufDeleteGenProg (((mkWhpCoreParams c U V w n_max, base), ep), rKey)
    let s' := (Memory.spec 0).clientState s prog
    let tr' := bufDelete (cTabWhp c) (bCharWhp n_max) tr rKey
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 2 * cTabWhp c + 8 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BufTrieMemRep base c U V w n_max ep tr' s'.mem ∧
    BufEpFrame base c U V w n_max ep s.mem s'.mem := by
  have hv_rt := mkBufRt_valid henv hep
  obtain ⟨hfr, hmc, hvp, hrep', hrw⟩ :=
    bufDeleteRtProg_spec hv_rt (mkBufRt_memRep_iff.mp hrep) hv (rKey := rKey)
  unfold bufDeleteGenProg
  have hrw_gen : Memory.RWConfined
      ((mkBufRt c U V w n_max base ep).childSet ∪ (mkBufRt c U V w n_max base ep).metaSet)
      (mkBufRt c U V w n_max base ep).metaSet s
      (mkBufRtGenProg ((mkWhpCoreParams c U V w n_max, base), ep) >>= fun rt =>
        bufDeleteRtProg (rt, rKey)) :=
    bufBindMkRt_rwConfined henv hrw
  have hdisj : Disjoint (mkBufRt c U V w n_max base ep).metaSet
      (mkBufRt c U V w n_max base ep).itemsSet := by
    rw [Set.disjoint_left]
    intro a ha1 ha2
    simp only [BufRt.metaSet, BufRt.itemsSet, BufRt.seg, Set.mem_Ico] at ha1 ha2
    have := hv_rt.hdisjMI
    omega
  obtain ⟨hst_g, -, hmc_g, hvp_g⟩ :=
    bufBindMkRt_spec (rtProg := fun rt => bufDeleteRtProg (rt, rKey)) henv hep rfl rfl hmc hvp
  refine ⟨hst_g ▸ hfr, hmc_g, hvp_g, ?_, ?_⟩
  · rw [hst_g]
    exact mkBufRt_memRep_iff.mpr hrep'
  · exact bufEpFrame_of_rwConfined henv.2.1 hep hrw_gen (fun _ ha => Or.inl (Or.inr ha))
      (BufRt.ItemsTailFrame.of_disjoint hv_rt.hw_pos hdisj fun _ ha => hrw_gen.mem_eq_of_not_mem ha)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
