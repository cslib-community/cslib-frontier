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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Helpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Tables
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Walk
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
import CslibFrontier.Tactic.Realize

/-!
# Parameter-Free `bufDeleteGenProg` Subroutine

Certified `O_c(1)` `bufDelete` clearing `nodeActive leaf := 0` while preserving `BufEpFrame`
and opposite-buffer representations.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufDeleteGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufDeleteGenProg_spec`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_bufDeleteGen`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- `BufRt` leaf helper for `bufDelete`: clears `nodeActive leaf := 0` if currently active. -/
@[irreducible] private def bufDeleteLeafRtProg (d : BufRt × ℕ) : Memory.Prog Unit := do
  let rt := d.1
  let idxLI ← pure (4 * d.2 + 2)
  let id1 ← readPackedGenProg (((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxLI)
  if id1 = 0 then
    pure ()
  else
    let idxAct ← pure (4 * d.2 + 3)
    let act ← readPackedGenProg (((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxAct)
    if act = 0 then
      pure ()
    else
      let zero_v ← pure 0
      writePackedGenProg ((((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxAct), zero_v)

private theorem bufDeleteLeafRtProg_eq (d : BufRt × ℕ) :
    bufDeleteLeafRtProg d = (do
      let rt := d.1
      let idxLI ← pure (4 * d.2 + 2)
      let id1 ← readPackedGenProg (((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxLI)
      if id1 = 0 then
        pure ()
      else
        let idxAct ← pure (4 * d.2 + 3)
        let act ← readPackedGenProg (((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxAct)
        if act = 0 then
          pure ()
        else
          let zero_v ← pure 0
          writePackedGenProg
            ((((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxAct), zero_v)) := by
  unfold bufDeleteLeafRtProg; rfl

private theorem realizes_bufDeleteLeafRt :
    Realizes .exact bufDeleteLeafRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => BufRtEnvGen w d.1 ∧ d.2 < brMaxNodes d.1)
      (fun _ _ => 0) := by
  unfold bufDeleteLeafRtProg
  have hrp := realizes_readPackedGen
  have hwp := realizes_writePackedGen
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨rt, leaf⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hleaf⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    dsimp only [mkBufRt, brMaxNodes] at hleaf
    obtain ⟨_, _, _, _, htm_le, _⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have h6mt : 6 * maxTrieNodesWhp c n_max ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans htm_le
    simp only [hcs] at *
    first
    | exact henv.fits_of_le_n_max (by omega)
    | exact rt_meta_safe henv hep (by omega)

/-- Parameter-free `bufDelete` (`d = (((cp, base), ep), rKey)`). -/
@[irreducible] def bufDeleteGenProg : ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (cp_base_ep, rKey) => do
    let rt ← mkBufRtGenProg cp_base_ep
    let one_v ← pure 1
    let zero_v ← pure 0
    let wres ← bufWalkLoopGenProg ((rt, (one_v, (zero_v, rKey))), brCTab rt)
    let (alive, leafRest) := wres
    if alive = 0 then
      pure ()
    else
      bufDeleteLeafRtProg (rt, leafRest.1)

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
  have hw := henv.2.1
  have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  obtain ⟨hnone, hsome⟩ :=
    bufWalkLoop_root_bind_spec (rKey := rKey) () bufDeleteLeafRtProg henv hep hrep hv
  set rt := mkBufRt c U V w n_max base ep
  have hd : BufRtDisj c w n_max rt := rt_disj_le c U V w n_max base ep hep
  have hm_seg := (rt_seg_le c U V w n_max base ep hep).meta_le
  obtain ⟨hna, hia, -, -, -, hpar, hlf, hit⟩ := bufTrieMemRep_iff_rt.mp hrep
  dsimp only
  unfold bufDeleteGenProg
  simp only [pure_bind]
  rcases hwk : bufWalk (bCharWhp n_max) tr.trieChild rKey (cTabWhp c) 0 0 with _ | leaf
  · obtain ⟨hst, -, hmc, hvp⟩ := hnone hwk
    rw [bufDelete, hwk, hst]
    exact ⟨rfl, hmc.trans_le (Nat.le_add_right _ _), hvp, hrep, BufEpFrame.refl _⟩
  -- The walk hands over to the leaf program at the unchanged state.
  obtain ⟨hlf_lt, hst, -, hmc, hvp⟩ := hsome leaf hwk
  rw [bufDeleteLeafRtProg_eq] at hst hmc hvp
  simp only [pure_bind] at hst hmc hvp
  have hidx2 : 4 * leaf + 2 < 6 * maxTrieNodesWhp c n_max := by omega
  have hidx3 : 4 * leaf + 3 < 6 * maxTrieNodesWhp c n_max := by omega
  obtain ⟨hli, hact⟩ := hlf leaf hlf_lt
  have hrd := CostBoundedStep.readPackedGen (F := base + largeSpaceWhp c U V w n_max) (s := s) hw
    hidx2 hm_seg hli
  simp only [bufDelete, hwk]
  by_cases hli0 : tr.nodeLeafItem leaf = 0
  · rw [ite_eq_left (Or.inl hli0)]
    exact CostBoundedStep.runSpec (.of_run hst rfl hmc hvp
      (hrd.bind (.if_pos hli0 (.pure s ())))) (by omega) hrep (.refl _)
  have hra := CostBoundedStep.readPackedGen (F := base + largeSpaceWhp c U V w n_max) (s := s) hw
    hidx3 hm_seg (hact hli0)
  by_cases hact0 : tr.nodeActive leaf = 0
  · rw [ite_eq_left (Or.inr hact0)]
    exact CostBoundedStep.runSpec (.of_run hst rfl hmc hvp
      (hrd.bind (.if_neg hli0 (hra.bind (.if_pos hact0 (.pure s ())))))) (by omega) hrep (.refl _)
  rw [ite_eq_right (not_or.mpr ⟨hli0, hact0⟩)]
  refine CostBoundedStep.runSpec (.of_run hst rfl hmc hvp (hrd.bind (.if_neg hli0
    (hra.bind (.if_neg hact0 (.writePackedGen hw hgk hidx3 hm_seg)))))) (by omega) ?_
    (bufEpFrame_writeMeta hw hep hidx3)
  -- Drop the layout facts so the `omega` calls on the table case splits below stay cheap.
  clear hm_seg hrd hra hst hmc hvp hnone hsome
  refine BufTables.bufTrieMemRep ((BufTables.of_rep hrep).writeMeta hd hw hidx3
    (Nat.two_pow_pos _)) hna hia (fun _ _ _ _ => rfl) (fun u hu1 hu => ?_) (fun u hu => ?_) hit
  · have := hpar u hu1 hu
    simp only [Function.update_apply]
    split_ifs <;> omega
  · have := hlf u hu
    simp only [Function.update_apply]
    split_ifs <;> omega

theorem realizes_bufDeleteGen :
    Realizes .exact bufDeleteGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      BufReadGenPre
      (fun _ _ => 0) := by
  unfold bufDeleteGenProg
  have hmrt := realizes_mkBufRtGen
  have hwl := realizes_bufWalkLoopGen
  have hdl := realizes_bufDeleteLeafRt
  realize
  all_goals
    rcases d with ⟨⟨⟨cp, base⟩, ep⟩, rKey⟩
    obtain ⟨c, U, V, w₀, n_max, tr, mapFn, henv, rfl, hep, hrep, hv⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    obtain ⟨hrt_st, hrt_res, _, _⟩ := mkBufRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) (ep := ep) hth s
    obtain ⟨hsafe, hw_st, _, _, _, hw_a1⟩ :=
      bufWalkLoop_spec henv hep hrep hv.bounds.1 hv.bounds.2.2.1 (cTabWhp c) 1 0 rKey hv.bounds.1
    have hw1 := hw_a1 rfl
    simp only [hrt_st, hrt_res] at *
    first
    | exact henv.fits_const (by decide)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact hsafe
    | exact ⟨c, U, V, w, n_max, base, ep, henv, hep, rfl⟩
    | (dsimp only [mkBufRt, brCTab, brMaxNodes] at *
       rcases hwk : bufWalk (bCharWhp n_max) tr.trieChild rKey (cTabWhp c) 0 0 with _ | leaf
       · rw [hwk] at hw1; omega
       · rw [hwk] at hw1
         obtain ⟨_, hw_eq, hlf_lt⟩ := hw1
         exact (congrArg (fun p => p.2.1) hw_eq) ▸ hlf_lt.trans_le hrep.1)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
