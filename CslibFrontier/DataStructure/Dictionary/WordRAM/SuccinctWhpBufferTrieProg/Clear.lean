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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.ClearLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame

/-!
# In-Place `bufClearStepsRtProg` and `bufClearStepsGenProg` Subroutines

Certified `O(k)` `bufClearSteps` incremental trie reset subroutines preserving `rt.MemRep`,
`rt.hdrSet ∪ rt.childSet ∪ rt.metaSet` framing, `BufEpFrame`, and opposite-buffer invariants.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufClearStepsGenPre`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufClearStepsRtProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufClearStepsGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufClearStepsRt`,
  `bufClearStepsRtProg_spec`, `bufClearStepsRtProg_framedTriple`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufClearStepsGen`,
  `realizes_bufClearStepsGen`, `bufClearStepsGenProg_spec`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- Precondition for `bufClearStepsGenProg` (`d = (((cp, base), ep), k)`). -/
@[expose] def BufClearStepsGenPre (w : ℕ) :
    ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((cp, base), ep), _), s =>
    ∃ c U V w₀ n_max tr,
      WhpLargeEnv c U V w₀ n_max w base ∧
      cp = mkWhpCoreParams c U V w₀ n_max ∧
      (ep = 0 ∨ ep = 1) ∧
      BufTrieMemRep base c U V w₀ n_max ep tr s.mem ∧
      ClearableBufTrie tr

/-- In-place `bufClearSteps` (`d = (rt, k)`). -/
@[irreducible] def bufClearStepsRtProg (d : BufRt × ℕ) : Memory.Prog Unit :=
  bufClearLoopGenProg ((d.1, ()), d.2)

theorem realizesBounded_bufClearStepsRt :
    RealizesBounded .exact bufClearStepsRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := Unit))
      BufRtClearStepsPre
      (fun _ _ => 0) := by
  unfold bufClearStepsRtProg
  have hcl := realizesBounded_bufClearLoopGen
  realize
  rcases d with ⟨rt, k⟩
  obtain ⟨hv, tr, hrep, hclr⟩ := h
  obtain ⟨hsafe, _, _, _, _, _⟩ := bufClearLoop_spec hv k tr s hrep hclr
  exact hsafe

theorem bufClearStepsRtProg_spec {w k : ℕ} {rt : BufRt} {tr : BufTrie} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem) (hclr : ClearableBufTrie tr) :
    let prog := bufClearStepsRtProg (rt, k)
    let s' := (Memory.spec 0).clientState s prog
    let tr' := bufClearSteps k tr
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 15 * k ∧
    ValidProg w rt.endAddr s prog ∧
    rt.MemRep tr' s'.mem ∧
    Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s prog := by
  unfold bufClearStepsRtProg
  exact bufClearLoop_spec hv k tr s hrep hclr |>.2

theorem bufClearStepsRtProg_framedTriple {w k : ℕ} {rt : BufRt} {tr : BufTrie} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfr : rt.inFrontier s.frontier)
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem) (hclr : ClearableBufTrie tr) :
    Memory.FramedTriple w s (bufClearStepsRtProg (rt, k)) (15 * k)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        rt.MemRep (bufClearSteps k tr) s'.mem := by
  obtain ⟨hfr_eq, hmc, hvp, hrep', hrw⟩ := bufClearStepsRtProg_spec hv hrep hclr (k := k)
  exact framedTriple_iff_realization.mpr
    ⟨hvp ⟨hwf, hfr⟩, hmc, hrw.modifies, hfr_eq, wellFormed_clientState hwf (hvp ⟨hwf, hfr⟩), hrep'⟩

/-- Parameter-free `bufClearSteps` (`d = (((cp, base), ep), k)`). -/
@[irreducible] def bufClearStepsGenProg (d : ((WhpCoreParams × ℕ) × ℕ) × ℕ) : Memory.Prog Unit := do
  let rt ← mkBufRtGenProg d.1
  bufClearStepsRtProg (rt, d.2)

theorem realizesBounded_bufClearStepsGen :
    RealizesBounded .exact bufClearStepsGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      BufClearStepsGenPre
      (fun _ _ => 0) := by
  unfold bufClearStepsGenProg
  have hmrt := realizesBounded_mkBufRtGen
  have hc_rt := realizesBounded_bufClearStepsRt
  realize
  all_goals
    rcases d with ⟨⟨⟨cp, base⟩, ep⟩, k⟩
    obtain ⟨c, U, V, w₀, n_max, tr, henv, rfl, hep, hrep, hclr⟩ := h
    obtain ⟨hrt_st, hrt_res, _, _⟩ := mkBufRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w₀) (n_max := n_max) (base := base) (ep := ep) henv.2.2.2.1 s
    have hw_eq := henv.2.2.1
    subst hw_eq
    first
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | (rw [hrt_st, hrt_res]
       exact ⟨mkBufRt_valid henv hep, tr, mkBufRt_memRep_iff.mp hrep, hclr⟩)

theorem realizes_bufClearStepsGen :
    Realizes .exact bufClearStepsGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      BufClearStepsGenPre
      (fun _ _ => 0) :=
  realizesBounded_bufClearStepsGen.toRealizes

theorem bufClearStepsGenProg_spec {c U V w n_max base ep k : ℕ}
    {tr : BufTrie} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hrep : BufTrieMemRep base c U V w n_max ep tr s.mem)
    (hclr : ClearableBufTrie tr) :
    let prog := bufClearStepsGenProg (((mkWhpCoreParams c U V w n_max, base), ep), k)
    let s' := (Memory.spec 0).clientState s prog
    let tr' := bufClearSteps k tr
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 15 * k ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BufTrieMemRep base c U V w n_max ep tr' s'.mem ∧
    BufEpFrame base c U V w n_max ep s.mem s'.mem := by
  have hv_rt := mkBufRt_valid henv hep
  obtain ⟨hfr, hmc, hvp, hrep', hrw⟩ :=
    bufClearStepsRtProg_spec hv_rt (mkBufRt_memRep_iff.mp hrep) hclr (k := k)
  unfold bufClearStepsGenProg
  have hrw_gen : Memory.RWConfined
      ((mkBufRt c U V w n_max base ep).hdrSet ∪ (mkBufRt c U V w n_max base ep).childSet ∪
        (mkBufRt c U V w n_max base ep).metaSet)
      ((mkBufRt c U V w n_max base ep).hdrSet ∪ (mkBufRt c U V w n_max base ep).childSet ∪
        (mkBufRt c U V w n_max base ep).metaSet) s
      (mkBufRtGenProg ((mkWhpCoreParams c U V w n_max, base), ep) >>= fun rt =>
        bufClearStepsRtProg (rt, k)) :=
    bufBindMkRt_rwConfined henv hrw
  obtain ⟨hst_g, -, hmc_g, hvp_g⟩ :=
    bufBindMkRt_spec (rtProg := fun rt => bufClearStepsRtProg (rt, k)) henv hep rfl rfl hmc hvp
  refine ⟨hst_g ▸ hfr, hmc_g, hvp_g, ?_, ?_⟩
  · rw [hst_g]
    exact mkBufRt_memRep_iff.mpr hrep'
  · exact bufEpFrame_of_rwConfined henv.2.1 hep hrw_gen Set.subset_union_left
      (BufRt.ItemsTailFrame.of_disjoint hv_rt.hw_pos (disjoint_hcm_items hv_rt)
        fun _ ha => hrw_gen.mem_eq_of_not_mem ha)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
