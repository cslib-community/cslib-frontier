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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Ensure
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.InsertLeaf
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame

/-!
# In-Place `bufInsertRtProg` and `bufInsertGenProg` Subroutines

Certified `O_c(1)` `bufInsert` combining `bufEnsureLoopGenProg` and `bufInsertLeafRtProg` while
preserving `rt.ownedSet` framing, `rt.ItemsTailFrame`, `BufEpFrame`, and `rt.MemRep`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufInsertGenPre`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufInsertRtProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufInsertGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufInsertRt`,
  `bufInsertRtProg_spec`, `bufInsertRtProg_framedTriple`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufInsertGen`,
  `realizes_bufInsertGen`, `bufInsertGenProg_spec`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- Precondition for `bufInsertGenProg` (`d = ((((cp, base), ep), rKey), (b, loc))`). -/
@[expose] def BufInsertGenPre (w : ℕ) :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((((cp, base), ep), _), (b, loc)), s =>
    ∃ c U V w₀ n_max tr mapFn,
      WhpLargeEnv c U V w₀ n_max w base ∧
      cp = mkWhpCoreParams c U V w₀ n_max ∧
      (ep = 0 ∨ ep = 1) ∧
      BufTrieMemRep base c U V w₀ n_max ep tr s.mem ∧
      ValidBufTrie (cTabWhp c) (bCharWhp n_max) tr mapFn ∧
      tr.nodeAlloc + cTabWhp c ≤ maxTrieNodesWhp c n_max ∧
      tr.itemAlloc < qEpochWhp n_max ∧
      b < numBucketsWhp n_max ∧
      loc < totalLocalCoordsWhp n_max

/-- In-place `bufInsert` (`d = ((rt, rKey), (b, loc))`). -/
@[irreducible] def bufInsertRtProg : (BufRt × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((rt, rKey), b_loc) => do
    let zero_v ← pure 0
    let eres ← bufEnsureLoopGenProg ((rt, (zero_v, rKey)), rt.cTab)
    bufInsertLeafRtProg ((rt, eres.1), b_loc)

/-- Child pointers and leaf items of a valid trie stay below their allocation counters. -/
private theorem validBufTrie_shape {cTab bChar : ℕ} {tr : BufTrie}
    {mapFn : ℕ → Option (ℕ × ℕ)} (hv : ValidBufTrie cTab bChar tr mapFn) :
    (∀ v ch, tr.trieChild v ch < tr.nodeAlloc) ∧
      ∀ w' < tr.nodeAlloc, tr.nodeLeafItem w' ≤ tr.itemAlloc :=
  ⟨fun v ch => (eq_or_ne (tr.trieChild v ch) 0).elim (fun h => h ▸ hv.bounds.1)
      (hv.bounds.2.2.1 v ch),
    fun w' hw' => (eq_or_ne (tr.nodeLeafItem w') 0).elim (fun h => h ▸ Nat.zero_le _)
      (hv.bounds.2.2.2 w' hw')⟩

theorem realizesBounded_bufInsertRt :
    RealizesBounded .exact bufInsertRtProg
      (WordEncoding.encode (α := (BufRt × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      BufRtInsertPre
      (fun _ _ => 0) := by
  unfold bufInsertRtProg
  have hel := realizesBounded_bufEnsureLoopGen
  have hil := realizesBounded_bufInsertLeafRt
  realize
  all_goals
    rcases d with ⟨⟨rt, rKey⟩, ⟨b, loc⟩⟩
    obtain ⟨hv, tr, mapFn, hrep, hvb, hna_cap, hia_cap⟩ := h
    obtain ⟨hchild_lt, hli_ia⟩ := validBufTrie_shape hvb
    obtain ⟨hsafe, _, hres1, _, _, hrep1, _, hlf_lt1, hia_eq1, hli_le1⟩ :=
      bufEnsureLoop_spec hv rt.cTab tr 0 rKey s hrep hvb.bounds.1 hna_cap hvb.bounds.1
        hchild_lt hli_ia
    first
    | exact hsafe
    | (dsimp only [BufInsertLeafPre]
       exact ⟨hv, _, hrep1, hres1 ▸ hlf_lt1, hia_eq1 ▸ hia_cap, hres1 ▸ hli_le1⟩)

theorem bufInsertRtProg_spec {w rKey b loc : ℕ} {rt : BufRt}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (hvb : ValidBufTrie rt.cTab rt.bChar tr mapFn)
    (hna : tr.nodeAlloc + rt.cTab ≤ rt.maxNodes) (hia : tr.itemAlloc < rt.qEp)
    (hb : b < 2 ^ rt.gBits) (hloc : loc < 2 ^ rt.gBits) :
    let prog := bufInsertRtProg ((rt, rKey), (b, loc))
    let s' := (Memory.spec 0).clientState s prog
    let tr' := bufInsert rt.cTab rt.bChar tr rKey b loc
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 20 * rt.cTab + 24 ∧
    ValidProg w rt.endAddr s prog ∧
    rt.MemRep tr' s'.mem ∧
    Memory.RWConfined rt.ownedSet rt.ownedSet s prog ∧
    rt.ItemsTailFrame s.mem s'.mem := by
  obtain ⟨hchild_lt, hli_ia⟩ := validBufTrie_shape hvb
  obtain ⟨_, hfr1, hres1, hmc1, hvp1, hrep1, hrw1, hlf_lt1, hia_eq1, hli_le1⟩ :=
    bufEnsureLoop_spec hv rt.cTab tr 0 rKey s hrep hvb.bounds.1 hna hvb.bounds.1 hchild_lt hli_ia
  set pPure := bufEnsurePath rt.bChar rKey rt.cTab 0 tr 0
  set eprog := bufEnsureLoopGenProg ((rt, (0, rKey)), rt.cTab)
  set s1 := (Memory.spec 0).clientState s eprog
  obtain ⟨hfr2, hmc2, hvp2, hrep2, hrw2, htail2⟩ :=
    bufInsertLeafRtProg_spec hv hrep1 hlf_lt1 (hia_eq1 ▸ hia) hli_le1 hb hloc (s1 := s1)
  have htail1 : rt.ItemsTailFrame s.mem s1.mem :=
    BufRt.ItemsTailFrame.of_disjoint hv.hw_pos (disjoint_hcm_items hv) fun _ ha =>
      hrw1.mem_eq_of_not_mem ha
  have hsub1 : rt.hdrSet ∪ rt.childSet ∪ rt.metaSet ⊆ rt.ownedSet := Set.subset_union_left
  have hsub2 : rt.hdrSet ∪ rt.metaSet ∪ rt.itemsSet ⊆ rt.ownedSet := by
    intro a ha
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl (Or.inl ha))
    · exact Or.inl (Or.inr ha)
    · exact Or.inr ha
  dsimp only
  unfold bufInsertRtProg
  simp only [pure_bind]
  have hs'_eq : (Memory.spec 0).clientState s
      (eprog >>= fun er => bufInsertLeafRtProg ((rt, er.1), (b, loc))) =
      (Memory.spec 0).clientState s1 (bufInsertLeafRtProg ((rt, pPure.2), (b, loc))) := by
    rw [clientState_bind, hres1]
  rw [hs'_eq]
  refine ⟨hfr2.trans hfr1, ?_, ?_, hrep2, ?_, htail1.trans htail2⟩
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    rw [hres1]
    change memoryCost eprog s + memoryCost (bufInsertLeafRtProg ((rt, pPure.2), (b, loc))) s1 ≤ _
    omega
  · exact validProg_bind hvp1 (by
      rw [hres1]
      exact hvp2)
  · simp only [← PFunctor.FreeM.bind_eq_bind]
    exact Memory.RWConfined.bind_same (hrw1.mono hsub1 hsub1)
      (by
        rw [hres1]
        exact hrw2.mono hsub2 hsub2)

theorem bufInsertRtProg_framedTriple {w rKey b loc : ℕ} {rt : BufRt}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfr : rt.inFrontier s.frontier)
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (hvb : ValidBufTrie rt.cTab rt.bChar tr mapFn)
    (hna : tr.nodeAlloc + rt.cTab ≤ rt.maxNodes) (hia : tr.itemAlloc < rt.qEp)
    (hb : b < 2 ^ rt.gBits) (hloc : loc < 2 ^ rt.gBits) :
    Memory.FramedTriple w s (bufInsertRtProg ((rt, rKey), (b, loc))) (20 * rt.cTab + 24)
      rt.ownedSet fun _ s' => s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        rt.MemRep (bufInsert rt.cTab rt.bChar tr rKey b loc) s'.mem ∧
        rt.ItemsTailFrame s.mem s'.mem := by
  obtain ⟨hfr_eq, hmc, hvp, hrep', hrw, htail⟩ :=
    bufInsertRtProg_spec hv hrep hvb hna hia hb hloc (rKey := rKey)
  exact framedTriple_iff_realization.mpr
    ⟨hvp ⟨hwf, hfr⟩, hmc, hrw.modifies, hfr_eq, wellFormed_clientState hwf (hvp ⟨hwf, hfr⟩),
      hrep', htail⟩

/-- Parameter-free `bufInsert` (`d = ((((cp, base), ep), rKey), (b, loc))`). -/
@[irreducible] def bufInsertGenProg :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((cp_base_ep, rKey), b_loc) => do
    let rt ← mkBufRtGenProg cp_base_ep
    bufInsertRtProg ((rt, rKey), b_loc)

theorem realizesBounded_bufInsertGen :
    RealizesBounded .exact bufInsertGenProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      BufInsertGenPre
      (fun _ _ => 0) := by
  unfold bufInsertGenProg
  have hmrt := realizesBounded_mkBufRtGen
  have hi_rt := realizesBounded_bufInsertRt
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨cp, base⟩, ep⟩, rKey⟩, ⟨b, loc⟩⟩
    obtain ⟨c, U, V, w₀, n_max, tr, mapFn, henv, rfl, hep, hrep, hv,
      hna_cap, hia_cap, _, _⟩ := h
    obtain ⟨hrt_st, hrt_res, _, _⟩ := mkBufRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w₀) (n_max := n_max) (base := base) (ep := ep) henv.2.2.2.1 s
    have hw_eq := henv.2.2.1
    subst hw_eq
    first
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | (rw [hrt_st, hrt_res]
       exact ⟨mkBufRt_valid henv hep, tr, mapFn, mkBufRt_memRep_iff.mp hrep, hv, hna_cap, hia_cap⟩)

theorem realizes_bufInsertGen :
    Realizes .exact bufInsertGenProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      BufInsertGenPre
      (fun _ _ => 0) :=
  realizesBounded_bufInsertGen.toRealizes

theorem bufInsertGenProg_spec {c U V w n_max base ep rKey b loc : ℕ}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hrep : BufTrieMemRep base c U V w n_max ep tr s.mem)
    (hv : ValidBufTrie (cTabWhp c) (bCharWhp n_max) tr mapFn)
    (hna_cap : tr.nodeAlloc + cTabWhp c ≤ maxTrieNodesWhp c n_max)
    (hia_cap : tr.itemAlloc < qEpochWhp n_max)
    (hb : b < numBucketsWhp n_max) (hloc : loc < totalLocalCoordsWhp n_max) :
    let prog := bufInsertGenProg ((((mkWhpCoreParams c U V w n_max, base), ep), rKey), (b, loc))
    let s' := (Memory.spec 0).clientState s prog
    let tr' := bufInsert (cTabWhp c) (bCharWhp n_max) tr rKey b loc
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 20 * cTabWhp c + 24 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BufTrieMemRep base c U V w n_max ep tr' s'.mem ∧
    BufEpFrame base c U V w n_max ep s.mem s'.mem := by
  have hth := henv.2.2.2.1
  have hM_le := henv.numBuckets_le_n_max
  have htl_lt := (large_bounds_lt_n_max hth).2.2.1
  have hb_g := lt_two_pow_globalPtrBits_of_le_n_max (n_max := n_max) (x := b) (by omega)
  have hloc_g := lt_two_pow_globalPtrBits_of_le_n_max (n_max := n_max) (x := loc) (by omega)
  obtain ⟨hfr, hmc, hvp, hrep', hrw, htail⟩ :=
    bufInsertRtProg_spec (mkBufRt_valid henv hep) (mkBufRt_memRep_iff.mp hrep) hv hna_cap hia_cap
      hb_g hloc_g (rKey := rKey)
  unfold bufInsertGenProg
  have hrw_gen : Memory.RWConfined (mkBufRt c U V w n_max base ep).ownedSet
      (mkBufRt c U V w n_max base ep).ownedSet s
      (mkBufRtGenProg ((mkWhpCoreParams c U V w n_max, base), ep) >>= fun rt =>
        bufInsertRtProg ((rt, rKey), (b, loc))) :=
    bufBindMkRt_rwConfined henv hrw
  obtain ⟨hst_g, -, hmc_g, hvp_g⟩ :=
    bufBindMkRt_spec (rtProg := fun rt => bufInsertRtProg ((rt, rKey), (b, loc)))
      henv hep rfl rfl hmc hvp
  refine ⟨hst_g ▸ hfr, hmc_g, hvp_g, ?_, ?_⟩
  · rw [hst_g]
    exact mkBufRt_memRep_iff.mpr hrep'
  · exact bufEpFrame_of_rwConfined henv.2.1 hep hrw_gen Set.Subset.rfl
      (hst_g ▸ htail)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
