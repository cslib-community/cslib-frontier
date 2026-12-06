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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Walk
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame

/-!
# In-Place `bufEverPresentRtProg` and `bufEverPresentGenProg` Subroutines

Certified `O_c(1)` `bufEverPresent` query over `BufRt` (`bufEverPresentRtProg`,
`bufEverPresentRtProg_framedTriple`) and its static `WhpCoreParams` wrapper `bufEverPresentGenProg`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufEverPresentRtProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufEverPresentGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufEverPresentRt`,
  `bufEverPresentRtProg_spec`, `bufEverPresentRtProg_framedTriple`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufEverPresentGen`,
  `realizes_bufEverPresentGen`, `bufEverPresentGenProg_spec`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- `BufRt` leaf helper for `bufEverPresent`. -/
private def bufEverLeafRtProg (d : BufRt × ℕ) : Memory.Prog ℕ := do
  let rt := d.1
  let idx ← pure (4 * d.2 + 2)
  let id1 ← readPackedGenProg (((rt.base, rt.offMeta), (rt.gBits, rt.w)), idx)
  if id1 = 0 then pure 0 else pure 1

private theorem realizesBounded_bufEverLeafRt :
    RealizesBounded .exact bufEverLeafRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => d.1.Valid w ∧ d.2 < d.1.maxNodes)
      (fun _ _ => 0) := by
  unfold bufEverLeafRtProg
  have hrp := realizesBounded_readPackedGen
  realize
  all_goals
    rcases d with ⟨rt, leaf⟩
    obtain ⟨hv, hleaf⟩ := h
    first
    | exact (rt_meta_slot_safe hv (by omega)).1
    | exact (rt_meta_slot_safe hv (by omega)).2

private theorem rwConfined_bufEverLeafRt {w leaf : ℕ} {rt : BufRt} {s : Memory.State}
    (hv : rt.Valid w) (hleaf : leaf < rt.maxNodes) :
    Memory.RWConfined rt.metaSet ∅ s (bufEverLeafRtProg (rt, leaf)) := by
  unfold bufEverLeafRtProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  refine Memory.RWConfined.bind_same
    (rwConfined_readPackedGen hv.hw_pos (show 4 * leaf + 2 < 6 * rt.maxNodes by omega)
      Set.Subset.rfl) ?_
  split_ifs <;> exact Memory.RWConfined.pure _

/-- In-place `bufEverPresent` (`d = (rt, rKey)`), returning `1` or `0`. -/
@[irreducible] def bufEverPresentRtProg : BufRt × ℕ → Memory.Prog ℕ
  | (rt, rKey) => do
    let one_v ← pure 1
    let zero_v ← pure 0
    let wres ← bufWalkLoopGenProg ((rt, (one_v, (zero_v, rKey))), rt.cTab)
    let (alive, leafRest) := wres
    if alive = 0 then
      pure 0
    else
      bufEverLeafRtProg (rt, leafRest.1)

theorem realizesBounded_bufEverPresentRt :
    RealizesBounded .exact bufEverPresentRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := ℕ))
      BufRtReadPre
      (fun _ _ => 0) := by
  unfold bufEverPresentRtProg
  simp only [pure_bind]
  exact realizesBounded_bufWalkLoop_root_bind (fun _ _ => Nat.two_pow_pos _)
    realizesBounded_bufEverLeafRt (fun hv hrep _ hlf_lt => ⟨hv, hlf_lt.trans_le hrep.1⟩)

theorem bufEverPresentRtProg_spec {w rKey : ℕ} {rt : BufRt}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (hvb : ValidBufTrie rt.cTab rt.bChar tr mapFn) :
    let prog := bufEverPresentRtProg (rt, rKey)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if bufEverPresent rt.cTab rt.bChar tr rKey then 1 else 0) ∧
    memoryCost prog s ≤ 2 * rt.cTab + 2 ∧
    ValidProg w rt.endAddr s prog ∧
    Memory.RWConfined (rt.childSet ∪ rt.metaSet) ∅ s prog := by
  obtain rfl := hv.hwEq
  have hw := hv.hw_pos
  obtain ⟨hnone, hsome⟩ := bufWalkLoop_root_bind_spec (rKey := rKey) 0 bufEverLeafRtProg hv hrep hvb
  have hm_seg := hv.meta_seg_le_end
  obtain ⟨hna_max, -, -, -, -, -, hlf, -⟩ := hrep
  rcases hwk : bufWalk rt.bChar tr.trieChild rKey rt.cTab 0 0 with _ | leaf
  · obtain ⟨hst, hres, hmc, hvp, hrw⟩ := hnone hwk
    unfold bufEverPresentRtProg bufEverPresent
    simp only [pure_bind, hwk]
    exact ⟨hst, hres, hmc.trans_le (Nat.le_add_right _ _), hvp,
      hrw.mono Set.subset_union_left Set.Subset.rfl⟩
  · obtain ⟨hlf_lt, hst, hres, hmc, hvp, hrw⟩ := hsome leaf hwk
    have hrw_leaf : Memory.RWConfined (rt.childSet ∪ rt.metaSet) ∅ s
        (bufEverLeafRtProg (rt, leaf)) :=
      (rwConfined_bufEverLeafRt hv (hlf_lt.trans_le hna_max)).mono
        Set.subset_union_right Set.Subset.rfl
    unfold bufEverLeafRtProg at hst hres hmc hvp
    simp only [pure_bind] at hst hres hmc hvp
    have hm2 : 4 * leaf + 2 < 6 * rt.maxNodes := by omega
    have hrw_all : Memory.RWConfined (rt.childSet ∪ rt.metaSet) ∅ s
        (bufEverPresentRtProg (rt, rKey)) := by
      unfold bufEverPresentRtProg
      exact hrw (rt.childSet ∪ rt.metaSet) ∅ Set.subset_union_left hrw_leaf
    suffices hspec :
        (Memory.spec 0).clientState s (bufEverPresentRtProg (rt, rKey)) = s ∧
        (Memory.spec 0).clientResult s (bufEverPresentRtProg (rt, rKey)) =
          (if bufEverPresent rt.cTab rt.bChar tr rKey then 1 else 0) ∧
        memoryCost (bufEverPresentRtProg (rt, rKey)) s ≤ 2 * rt.cTab + 2 ∧
        ValidProg rt.w rt.endAddr s (bufEverPresentRtProg (rt, rKey)) by
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, hrw_all⟩
    unfold bufEverPresentRtProg
    simp only [pure_bind]
    refine (CostBoundedStep.of_run hst hres hmc hvp
      ((CostBoundedStep.readPackedGen hw hm2 hm_seg (hlf leaf hlf_lt).1).bind
        (.ite (.pure s 0) (.pure s 1)))).toSpec ?_
    by_cases hli : tr.nodeLeafItem leaf = 0 <;> simp [bufEverPresent, hwk, hli]

theorem bufEverPresentRtProg_framedTriple {w rKey : ℕ} {rt : BufRt}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (hv : rt.Valid w) (hfr : rt.inFrontier s.frontier) (hrep : rt.MemRep tr s.mem)
    (hvb : ValidBufTrie rt.cTab rt.bChar tr mapFn) :
    Memory.FramedTriple w s (bufEverPresentRtProg (rt, rKey)) (2 * rt.cTab + 2) ∅ fun r t =>
      t = s ∧ r = (if bufEverPresent rt.cTab rt.bChar tr rKey then 1 else 0) := by
  obtain ⟨hst, hres, hmc, _, hrw⟩ := bufEverPresentRtProg_spec hv hrep hvb (rKey := rKey)
  exact framedTriple_iff_realization.mpr
    ⟨rwConfined_readOnly_validHistory hrw fun a ha => lt_of_lt_of_le (hv.owned_lt_end a
      (Or.inl (ha.elim (fun h => Or.inl (Or.inr h)) Or.inr))) hfr,
     hmc, hrw.modifies, hst, hres⟩

/-- Parameter-free `bufEverPresent` (`d = (((cp, base), ep), rKey)`), returning `1` or `0`. -/
@[irreducible] def bufEverPresentGenProg : ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (cp_base_ep, rKey) => do
    let rt ← mkBufRtGenProg cp_base_ep
    bufEverPresentRtProg (rt, rKey)

theorem realizesBounded_bufEverPresentGen :
    RealizesBounded .exact bufEverPresentGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      BufReadGenPre
      (fun _ _ => 0) := by
  unfold bufEverPresentGenProg
  exact realizesBounded_bufBindMkRt realizesBounded_bufEverPresentRt

theorem realizes_bufEverPresentGen :
    Realizes .exact bufEverPresentGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      BufReadGenPre
      (fun _ _ => 0) :=
  realizesBounded_bufEverPresentGen.toRealizes

theorem bufEverPresentGenProg_spec {c U V w n_max base ep rKey : ℕ}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hrep : BufTrieMemRep base c U V w n_max ep tr s.mem)
    (hv : ValidBufTrie (cTabWhp c) (bCharWhp n_max) tr mapFn) :
    let prog := bufEverPresentGenProg (((mkWhpCoreParams c U V w n_max, base), ep), rKey)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if bufEverPresent (cTabWhp c) (bCharWhp n_max) tr rKey then 1 else 0) ∧
    memoryCost prog s ≤ 2 * cTabWhp c + 2 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  obtain ⟨hst, hres, hmc, hvp, -⟩ :=
    bufEverPresentRtProg_spec (mkBufRt_valid henv hep) (mkBufRt_memRep_iff.mp hrep) hv
      (rKey := rKey)
  unfold bufEverPresentGenProg
  exact bufBindMkRt_spec henv hep hst hres hmc hvp

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
