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
# In-Place `bufLookupRtProg` and `bufLookupGenProg` Subroutines

Certified `O_c(1)` `bufLookup` returning `(1, (b, loc))` on active match and `(0, (0, 0))`
otherwise without mutating memory.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufLookupRtProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufLookupGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufLookupRt`,
  `bufLookupRtProg_spec`, `bufLookupRtProg_framedTriple`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufLookupGen`,
  `realizes_bufLookupGen`, `bufLookupGenProg_spec`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- `BufRt` leaf helper for `bufLookup`: checks `nodeLeafItem` and `nodeActive`, then reads
`(b, loc)`. -/
@[irreducible] private def bufLookupLeafRtProg (d : BufRt × ℕ) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let rt := d.1
  let idxLI ← pure (4 * d.2 + 2)
  let id1 ← readPackedGenProg (((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxLI)
  if id1 = 0 then
    pure (0, (0, 0))
  else
    let idxAct ← pure (4 * d.2 + 3)
    let act ← readPackedGenProg (((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxAct)
    if act = 0 then
      pure (0, (0, 0))
    else
      let id ← pure (id1 - 1)
      bufReadItemPairRtProg (rt, id)

/-- Precondition for `bufLookupLeafRtProg`. -/
private def BufLookupLeafPre (w : ℕ) (d : BufRt × ℕ) (s : Memory.State) : Prop :=
  d.1.Valid w ∧ ∃ tr, d.1.MemRep tr s.mem ∧
    d.2 < tr.nodeAlloc ∧ (tr.nodeLeafItem d.2 ≠ 0 → tr.nodeLeafItem d.2 ≤ tr.itemAlloc)

private theorem realizesBounded_bufLookupLeafRt :
    RealizesBounded .exact bufLookupLeafRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      BufLookupLeafPre
      (fun _ _ => 0) := by
  unfold bufLookupLeafRtProg
  have hrp := realizesBounded_readPackedGen
  have hrip := realizesBounded_bufReadItemPairRt
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨rt, leaf⟩
    obtain ⟨hv, tr, hrep, hleaf, hli_le⟩ := h
    have hna_max := hrep.1
    have hia_le := hrep.2.1
    have hrep_li : rt.rdMeta s.mem (4 * leaf + 2) = tr.nodeLeafItem leaf :=
      (hrep.2.2.2.2.2.2.1 leaf hleaf).1
    simp only [hcs] at *
    first
    | exact (rt_meta_slot_safe hv (by omega)).1
    | exact (rt_meta_slot_safe hv (by omega)).2
    | (simp only [clientResult_readPackedGen] at *
       dsimp only [BufRt.rdMeta] at hrep_li
       rw [hrep_li] at *
       have hnz : tr.nodeLeafItem leaf ≠ 0 := by omega
       have hle := hli_le hnz
       first
       | exact hv
       | exact by omega)

private theorem rwConfined_bufLookupLeafRt {w leaf : ℕ} {rt : BufRt}
    {tr : BufTrie} {s : Memory.State} (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (hleaf : leaf < tr.nodeAlloc)
    (hli_le : tr.nodeLeafItem leaf ≠ 0 → tr.nodeLeafItem leaf ≤ tr.itemAlloc) :
    Memory.RWConfined (rt.metaSet ∪ rt.itemsSet) ∅ s (bufLookupLeafRtProg (rt, leaf)) := by
  have hw := hv.hw_pos
  have hna := hrep.1
  have hia := hrep.2.1
  have hmR : rt.metaSet ⊆ rt.metaSet ∪ rt.itemsSet := Set.subset_union_left
  have hiR : rt.itemsSet ⊆ rt.metaSet ∪ rt.itemsSet := Set.subset_union_right
  unfold bufLookupLeafRtProg
  refine rwConfined_readPackedGen_bind hw (show 4 * leaf + 2 < 6 * rt.maxNodes by omega) hmR ?_
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) (fun hnz => ?_)
  refine rwConfined_readPackedGen_bind hw (show 4 * leaf + 3 < 6 * rt.maxNodes by omega) hmR ?_
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) (fun _ => ?_)
  have hli_eq : rt.rdMeta s.mem (4 * leaf + 2) = tr.nodeLeafItem leaf :=
    (hrep.2.2.2.2.2.2.1 leaf hleaf).1
  dsimp only [BufRt.rdMeta] at hli_eq
  dsimp only at *
  rw [hli_eq] at hnz ⊢
  have hle := hli_le hnz
  exact (rwConfined_bufReadItemPairRt hv (by omega)).mono hiR Set.Subset.rfl

/-- In-place `bufLookup` (`d = (rt, rKey)`), returning `(0, (0, 0))` on `none` and
`(1, (b, loc))` on `some (b, loc)`. -/
@[irreducible] def bufLookupRtProg : BufRt × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (rt, rKey) => do
    let one_v ← pure 1
    let zero_v ← pure 0
    let wres ← bufWalkLoopGenProg ((rt, (one_v, (zero_v, rKey))), rt.cTab)
    let (alive, leafRest) := wres
    if alive = 0 then
      pure (0, (0, 0))
    else
      bufLookupLeafRtProg (rt, leafRest.1)

theorem realizesBounded_bufLookupRt :
    RealizesBounded .exact bufLookupRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      BufRtReadPre
      (fun _ _ => 0) := by
  unfold bufLookupRtProg
  simp only [pure_bind]
  exact realizesBounded_bufWalkLoop_root_bind
    (fun _ i => by
      fin_cases i
      all_goals exact Nat.two_pow_pos _)
    realizesBounded_bufLookupLeafRt
    (fun hv hrep hvb hlf_lt => ⟨hv, _, hrep, hlf_lt, fun hnz => hvb.bounds.2.2.2 _ hlf_lt hnz⟩)

private theorem bufLookupRt_leaf_spec {rKey C : ℕ} {rt : BufRt} {tr : BufTrie}
    {s : Memory.State} {res : ℕ × (ℕ × ℕ)}
    (hrw_all : Memory.RWConfined (rt.childSet ∪ rt.metaSet ∪ rt.itemsSet) ∅ s
      (bufLookupRtProg (rt, rKey)))
    (hstep : CostBoundedStep rt.w rt.endAddr s (bufLookupRtProg (rt, rKey)) s res C)
    (hres_eq : res = (match bufLookup rt.cTab rt.bChar tr rKey with
      | none => (0, (0, 0))
      | some (b, loc) => (1, (b, loc))))
    (hC : C ≤ 2 * rt.cTab + 8) :
    let prog := bufLookupRtProg (rt, rKey)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (match bufLookup rt.cTab rt.bChar tr rKey with
       | none => (0, (0, 0))
       | some (b, loc) => (1, (b, loc))) ∧
    memoryCost prog s ≤ 2 * rt.cTab + 8 ∧
    ValidProg rt.w rt.endAddr s prog ∧
    Memory.RWConfined (rt.childSet ∪ rt.metaSet ∪ rt.itemsSet) ∅ s prog :=
  let ⟨h1, h2, h3, h4⟩ := hstep.toSpec hres_eq hC
  ⟨h1, h2, h3, h4, hrw_all⟩

theorem bufLookupRtProg_spec {w rKey : ℕ} {rt : BufRt}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (hvb : ValidBufTrie rt.cTab rt.bChar tr mapFn) :
    let prog := bufLookupRtProg (rt, rKey)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (match bufLookup rt.cTab rt.bChar tr rKey with
       | none => (0, (0, 0))
       | some (b, loc) => (1, (b, loc))) ∧
    memoryCost prog s ≤ 2 * rt.cTab + 8 ∧
    ValidProg w rt.endAddr s prog ∧
    Memory.RWConfined (rt.childSet ∪ rt.metaSet ∪ rt.itemsSet) ∅ s prog := by
  obtain rfl := hv.hwEq
  have hw := hv.hw_pos
  obtain ⟨hnone, hsome⟩ := bufWalkLoop_root_bind_spec (rKey := rKey) (0, (0, 0))
    bufLookupLeafRtProg hv hrep hvb
  have hm_seg := hv.meta_seg_le_end
  have hrep' := hrep
  obtain ⟨hna_max, -, -, -, -, -, hlf, hit⟩ := hrep'
  rcases hwk : bufWalk rt.bChar tr.trieChild rKey rt.cTab 0 0 with _ | leaf
  · obtain ⟨hst, hres, hmc, hvp, hrw⟩ := hnone hwk
    unfold bufLookupRtProg
    simp only [pure_bind]
    exact ⟨hst, by simp [bufLookup, hwk, hres], hmc.trans_le (Nat.le_add_right _ 8), hvp,
      hrw.mono (fun _ ha => Or.inl (Or.inl ha)) Set.Subset.rfl⟩
  · obtain ⟨hlf_lt, hst, hres, hmc, hvp, hrw⟩ := hsome leaf hwk
    obtain ⟨hli, hact⟩ := hlf leaf hlf_lt
    have hrw_leaf : Memory.RWConfined (rt.childSet ∪ rt.metaSet ∪ rt.itemsSet) ∅ s
        (bufLookupLeafRtProg (rt, leaf)) :=
      (rwConfined_bufLookupLeafRt hv hrep hlf_lt
        (fun hnz => hvb.bounds.2.2.2 leaf hlf_lt hnz)).mono
        (fun _ (ha : _ ∈ rt.metaSet ∪ rt.itemsSet) =>
          ha.elim (fun h => Or.inl (Or.inr h)) Or.inr)
        Set.Subset.rfl
    have hrw_all : Memory.RWConfined (rt.childSet ∪ rt.metaSet ∪ rt.itemsSet) ∅ s
        (bufLookupRtProg (rt, rKey)) := by
      unfold bufLookupRtProg
      simp only [pure_bind]
      exact hrw _ ∅ (fun _ ha => Or.inl (Or.inl ha)) hrw_leaf
    have hm2 : 4 * leaf + 2 < 6 * rt.maxNodes := by omega
    have hm3 : 4 * leaf + 3 < 6 * rt.maxNodes := by omega
    have hrd := CostBoundedStep.readPackedGen (F := rt.endAddr) (s := s) hw hm2 hm_seg hli
    by_cases hli0 : tr.nodeLeafItem leaf = 0
    · refine bufLookupRt_leaf_spec hrw_all (by
          unfold bufLookupRtProg bufLookupLeafRtProg
          unfold bufLookupLeafRtProg at hst hres hmc hvp
          simp only [pure_bind] at hst hres hmc hvp ⊢
          exact CostBoundedStep.of_run hst hres hmc hvp (hrd.bind (.if_pos hli0 (.pure s _))))
        (by simp [bufLookup, hwk, hli0]) (by omega)
    · have hid : tr.nodeLeafItem leaf - 1 < tr.itemAlloc := by
        have := hvb.bounds.2.2.2 leaf hlf_lt hli0
        omega
      obtain ⟨-, hb, hloc⟩ := hit _ hid
      refine bufLookupRt_leaf_spec hrw_all (by
          unfold bufLookupRtProg bufLookupLeafRtProg
          unfold bufLookupLeafRtProg at hst hres hmc hvp
          simp only [pure_bind] at hst hres hmc hvp ⊢
          exact CostBoundedStep.of_run hst hres hmc hvp (hrd.bind (.if_neg hli0
            ((CostBoundedStep.readPackedGen hw hm3 hm_seg (hact hli0)).bind
              (.ite (.mono (.pure s (0, (0, 0))))
                (bufReadItemPairRtProg_step hv (hid.trans_le hrep.2.1) hb hloc))))))
        (by by_cases ha : tr.nodeActive leaf = 0 <;> simp [bufLookup, hwk, hli0, ha]) (by omega)

theorem bufLookupRtProg_framedTriple {w rKey : ℕ} {rt : BufRt}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (hv : rt.Valid w) (hfr : rt.inFrontier s.frontier) (hrep : rt.MemRep tr s.mem)
    (hvb : ValidBufTrie rt.cTab rt.bChar tr mapFn) :
    Memory.FramedTriple w s (bufLookupRtProg (rt, rKey)) (2 * rt.cTab + 8) ∅ fun r t =>
      t = s ∧ r = (match bufLookup rt.cTab rt.bChar tr rKey with
        | none => (0, (0, 0)) | some (b, loc) => (1, (b, loc))) := by
  obtain ⟨hst, hres, hmc, _, hrw⟩ := bufLookupRtProg_spec hv hrep hvb (rKey := rKey)
  exact framedTriple_iff_realization.mpr
    ⟨rwConfined_readOnly_validHistory hrw fun a ha => lt_of_lt_of_le (hv.owned_lt_end a
      (ha.elim (fun h => Or.inl (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)) Or.inr)) hfr,
     hmc, hrw.modifies, hst, hres⟩

/-- Parameter-free `bufLookup` (`d = (((cp, base), ep), rKey)`), returning `(0, (0, 0))` on `none`
and `(1, (b, loc))` on `some (b, loc)`. -/
@[irreducible] def bufLookupGenProg : ((WhpCoreParams × ℕ) × ℕ) × ℕ →
    Memory.Prog (ℕ × (ℕ × ℕ))
  | (cp_base_ep, rKey) => do
    let rt ← mkBufRtGenProg cp_base_ep
    bufLookupRtProg (rt, rKey)

theorem realizesBounded_bufLookupGen :
    RealizesBounded .exact bufLookupGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      BufReadGenPre
      (fun _ _ => 0) := by
  unfold bufLookupGenProg
  exact realizesBounded_bufBindMkRt realizesBounded_bufLookupRt

theorem realizes_bufLookupGen :
    Realizes .exact bufLookupGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      BufReadGenPre
      (fun _ _ => 0) :=
  realizesBounded_bufLookupGen.toRealizes

theorem bufLookupGenProg_spec {c U V w n_max base ep rKey : ℕ}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hrep : BufTrieMemRep base c U V w n_max ep tr s.mem)
    (hv : ValidBufTrie (cTabWhp c) (bCharWhp n_max) tr mapFn) :
    let prog := bufLookupGenProg (((mkWhpCoreParams c U V w n_max, base), ep), rKey)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (match bufLookup (cTabWhp c) (bCharWhp n_max) tr rKey with
       | none => (0, (0, 0))
       | some (b, loc) => (1, (b, loc))) ∧
    memoryCost prog s ≤ 2 * cTabWhp c + 8 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  obtain ⟨hst, hres, hmc, hvp, -⟩ :=
    bufLookupRtProg_spec (mkBufRt_valid henv hep) (mkBufRt_memRep_iff.mp hrep) hv (rKey := rKey)
  unfold bufLookupGenProg
  exact bufBindMkRt_spec henv hep hst hres hmc hvp

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
