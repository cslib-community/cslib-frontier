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
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Helpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Tables

/-!
# Internal Path-Allocation Loop (`bufEnsureLoopGenProg`)

Internal node-allocating path builder shared privately with `Insert`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufEnsureLoopGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufEnsureLoopGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufEnsureLoop_spec`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- Write `(nodeParent u, nodeChar u, nodeLeafItem u) := (cur, ch, 0)` for a freshly allocated
trie node `u < maxNodes` (`d = ((rt, u), (cur, ch))`). -/
@[irreducible] private def bufAllocMetaRtProg (d : (BufRt × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let rt := d.1.1
  let u ← pure d.1.2
  let idx0 ← pure (4 * u)
  let idx1 ← pure (4 * u + 1)
  let idx2 ← pure (4 * u + 2)
  let zero_v ← pure 0
  writePackedGenProg ((((rt.base, rt.offMeta), (rt.gBits, rt.w)), idx0), d.2.1)
  writePackedGenProg ((((rt.base, rt.offMeta), (rt.gBits, rt.w)), idx1), d.2.2)
  writePackedGenProg ((((rt.base, rt.offMeta), (rt.gBits, rt.w)), idx2), zero_v)

private theorem realizesBounded_bufAllocMetaRt :
    RealizesBounded .exact bufAllocMetaRtProg
      (WordEncoding.encode (α := (BufRt × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => d.1.1.Valid w ∧ d.1.2 < d.1.1.maxNodes)
      (fun _ _ => 0) := by
  unfold bufAllocMetaRtProg
  have hwp := realizesBounded_writePackedGen
  realize
  all_goals
    rcases d with ⟨⟨rt, u⟩, ⟨cur, ch⟩⟩
    obtain ⟨hv, hu⟩ := h
    first
    | exact (rt_meta_slot_safe hv (by omega)).1
    | exact (rt_meta_slot_safe hv (by omega)).2

/-- Allocate one missing child node `u := nodeAlloc` along `(cur, ch)`
(`d = ((rt, (cur, ch)), r_nxt)`). -/
@[irreducible] private def bufAllocNodeRtProg
    (d : (BufRt × (ℕ × ℕ)) × ℕ) : Memory.Prog (ℕ × ℕ) := do
  let rt := d.1.1
  let cur ← pure d.1.2.1
  let ch ← pure d.1.2.2
  let addrNA ← pure (rt.base + rt.hdrNA)
  let u ← Memory.read addrNA
  let u1 ← pure (u + 1)
  Memory.write addrNA u1
  let idxC ← pure (cur * rt.powBChar + ch)
  writePackedGenProg ((((rt.base, rt.offChild), (rt.gBits, rt.w)), idxC), u)
  bufAllocMetaRtProg ((rt, u), (cur, ch))
  pure (u, d.2)

private theorem memoryCost_bufAllocNodeRtProg (d : (BufRt × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (bufAllocNodeRtProg d) s = 18 := by
  unfold bufAllocNodeRtProg bufAllocMetaRtProg
  simp only [pure_bind, memoryCost_bind', memoryCost_memRead_and_write.1,
    memoryCost_memRead_and_write.2, memoryCost_writePackedGen, memoryCost_pure]

/-- Precondition for `bufAllocNodeRtProg`. -/
private def BufAllocNodePre (w : ℕ) (d : (BufRt × (ℕ × ℕ)) × ℕ) (s : Memory.State) : Prop :=
  d.1.1.Valid w ∧
  d.1.2.1 < d.1.1.maxNodes ∧
  d.1.2.2 < d.1.1.powBChar ∧
  s.mem (d.1.1.base + d.1.1.hdrNA) < d.1.1.maxNodes

private theorem realizesBounded_bufAllocNodeRt :
    RealizesBounded .exact bufAllocNodeRtProg
      (WordEncoding.encode (α := (BufRt × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      BufAllocNodePre
      (fun _ _ => 0) := by
  unfold bufAllocNodeRtProg
  have hwp := realizesBounded_writePackedGen
  have ham := realizesBounded_bufAllocMetaRt
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  have hcr_r : ∀ a s', (Memory.spec 0).clientResult s' (Memory.read a) = s'.mem a := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨⟨rt, ⟨cur, ch⟩⟩, r_nxt⟩
    obtain ⟨hv, hcur, hch, hu_lt⟩ := h
    obtain ⟨hfit, hsafe⟩ :=
      rt_child_slot_safe hv (mul_add_lt_mul_bound hcur hch)
    simp only [hcs_r, hcr_r] at *
    first
    | exact hv.fits_hdrNA
    | exact (rt_meta_slot_safe hv (by omega)).1
    | exact hfit
    | exact hsafe
    | exact hv
    | exact hu_lt

private theorem rwConfined_bufAllocNodeRt {w cur ch r_nxt : ℕ} {rt : BufRt} {s : Memory.State}
    (hv : rt.Valid w) (hcur : cur < rt.maxNodes) (hch : ch < rt.powBChar)
    (hu_lt : s.mem (rt.base + rt.hdrNA) < rt.maxNodes) :
    Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s (bufAllocNodeRtProg ((rt, (cur, ch)), r_nxt)) := by
  have hw := hv.hw_pos
  have hidxC := mul_add_lt_mul_bound hcur hch
  set u := s.mem (rt.base + rt.hdrNA)
  have haNA : rt.base + rt.hdrNA ∈ rt.hdrSet ∪ rt.childSet ∪ rt.metaSet :=
    Or.inl (Or.inl (Or.inl rfl))
  have hcR : rt.childSet ⊆ rt.hdrSet ∪ rt.childSet ∪ rt.metaSet :=
    fun _ ha => Or.inl (Or.inr ha)
  have hmR : rt.metaSet ⊆ rt.hdrSet ∪ rt.childSet ∪ rt.metaSet := fun _ ha => Or.inr ha
  have hm0 : 4 * u < 6 * rt.maxNodes := by omega
  have hm1 : 4 * u + 1 < 6 * rt.maxNodes := by omega
  have hm2 : 4 * u + 2 < 6 * rt.maxNodes := by omega
  have hmeta : ∀ s0, Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s0 (bufAllocMetaRtProg ((rt, u), (cur, ch))) := by
    intro s0
    unfold bufAllocMetaRtProg
    simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
    refine Memory.RWConfined.bind_same
      (rwConfined_writePackedGen (N := rt.metaEntries) hw hm0 hmR hmR) ?_
    refine Memory.RWConfined.bind_same
      (rwConfined_writePackedGen (N := rt.metaEntries) hw hm1 hmR hmR) ?_
    exact rwConfined_writePackedGen (N := rt.metaEntries) hw hm2 hmR hmR
  unfold bufAllocNodeRtProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  refine Memory.RWConfined.read_bind haNA (Memory.RWConfined.write_bind haNA ?_)
  refine Memory.RWConfined.bind_same (rwConfined_writePackedGen hw hidxC hcR hcR) ?_
  refine Memory.RWConfined.bind_same (hmeta _) ?_
  exact Memory.RWConfined.pure _

private theorem bufAllocNodeRt_step {w cur ch r_nxt : ℕ} {rt : BufRt}
    {tr : BufTrie} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (hu_lt : tr.nodeAlloc < rt.maxNodes) (hcur : cur < tr.nodeAlloc) (hch : ch < rt.powBChar) :
    CostBoundedStep w rt.endAddr s
      (bufAllocNodeRtProg ((rt, (cur, ch)), r_nxt))
      { mem := writePacked (rt.base + rt.offMeta) rt.gBits rt.w
          (writePacked (rt.base + rt.offMeta) rt.gBits rt.w
            (writePacked (rt.base + rt.offMeta) rt.gBits rt.w
              (writePacked (rt.base + rt.offChild) rt.gBits rt.w
                (Function.update s.mem (rt.base + rt.hdrNA) (tr.nodeAlloc + 1))
                (cur * rt.powBChar + ch) tr.nodeAlloc)
              (4 * tr.nodeAlloc) cur) (4 * tr.nodeAlloc + 1) ch) (4 * tr.nodeAlloc + 2) 0,
        frontier := s.frontier } (tr.nodeAlloc, r_nxt) 18 := by
  obtain rfl := hv.hwEq
  have hw := hv.hw_pos
  have hgk := hv.hgBits
  have hT := BufTables.of_rep hrep
  have hc_seg := hv.child_seg_le_end
  have hm_seg := hv.meta_seg_le_end
  have hidxC := mul_add_lt_mul_bound (hcur.trans hu_lt) hch
  have hi0 : 4 * tr.nodeAlloc < 6 * rt.maxNodes := by omega
  have hi1 : 4 * tr.nodeAlloc + 1 < 6 * rt.maxNodes := by omega
  have hi2 : 4 * tr.nodeAlloc + 2 < 6 * rt.maxNodes := by omega
  unfold bufAllocNodeRtProg bufAllocMetaRtProg
  simp only [pure_bind]
  exact .mono ((CostBoundedStep.memRead hv.hdrNA_lt_end hT.hdrNA_eq).bind
    ((CostBoundedStep.memWrite hv.hdrNA_lt_end (hv.fits_four_maxNodes.of_le (by omega))).bind
    ((CostBoundedStep.writePackedGen hw hgk hidxC hc_seg).bind
    (((CostBoundedStep.writePackedGen hw hgk hi0 hm_seg).bind
      ((CostBoundedStep.writePackedGen hw hgk hi1 hm_seg).bind
        (CostBoundedStep.writePackedGen hw hgk hi2 hm_seg))).bind
      (.pure _ _)))))

private theorem bufAllocNodeRtProg_spec {w cur ch r_nxt : ℕ} {rt : BufRt}
    {tr : BufTrie} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (hu_lt : tr.nodeAlloc < rt.maxNodes) (hcur : cur < tr.nodeAlloc) (hch : ch < rt.powBChar) :
    let prog := bufAllocNodeRtProg ((rt, (cur, ch)), r_nxt)
    let u := tr.nodeAlloc
    let tr1 : BufTrie :=
      { tr with
        nodeAlloc := u + 1
        trieChild := Function.update tr.trieChild cur (Function.update (tr.trieChild cur) ch u)
        nodeParent := Function.update tr.nodeParent u cur
        nodeChar := Function.update tr.nodeChar u ch
        nodeLeafItem := Function.update tr.nodeLeafItem u 0 }
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (u, r_nxt) ∧
    ValidProg w rt.endAddr s prog ∧
    rt.MemRep tr1 s'.mem ∧
    Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s prog := by
  have hrep' := hrep
  obtain ⟨-, hia, -, -, -, hpar, hlf, hit⟩ := hrep'
  have hT := BufTables.of_rep hrep
  set u := tr.nodeAlloc
  have hcur_max : cur < rt.maxNodes := hcur.trans hu_lt
  have hu_g : u < 2 ^ rt.gBits := hu_lt.trans hv.hmaxNodesCap
  have hcur_g : cur < 2 ^ rt.gBits := hcur_max.trans hv.hmaxNodesCap
  have hch_g : ch < 2 ^ rt.gBits :=
    hch.trans_le (hv.hpowBChar ▸ Nat.pow_le_pow_right (by decide) hv.hbCharG)
  have hstep := bufAllocNodeRt_step hv hrep hu_lt hcur hch (r_nxt := r_nxt)
  dsimp only
  rw [hstep.clientState_eq]
  refine ⟨rfl, hstep.clientResult_eq, hstep.validProg, ?_,
    rwConfined_bufAllocNodeRt hv hcur_max hch (hT.hdrNA_eq.symm ▸ hu_lt)⟩
  clear hstep
  refine (((((hT.writeHdrNA hv (u + 1)).writeChild hv hcur_max hch hu_g).writeMeta hv
    (show 4 * u < 6 * rt.maxNodes by omega) hcur_g).writeMeta hv
    (show 4 * u + 1 < 6 * rt.maxNodes by omega) hch_g).writeMeta hv
    (show 4 * u + 2 < 6 * rt.maxNodes by omega)
    (Nat.two_pow_pos _)).memRep (show u + 1 ≤ _ by omega) hia (fun _ _ _ _ => rfl)
    (fun v hv1 hv' => ?_) (fun v hv' => ?_) hit
  · obtain hv' | rfl := Nat.lt_succ_iff_lt_or_eq.mp hv'
    · have := hpar v hv1 hv'
      simp only [Function.update_apply]
      split_ifs <;> omega
    · simp only [Function.update_apply]
      split_ifs <;> omega
  · obtain hv' | rfl := Nat.lt_succ_iff_lt_or_eq.mp hv'
    · have := hlf v hv'
      simp only [Function.update_apply]
      split_ifs <;> omega
    · simp only [Function.update_apply]
      split_ifs <;> omega

/-- Precondition for one step of `bufEnsurePath` (`p = (rt, (cur, r_cur))`). -/
def BufEnsureStepPre (w : ℕ) : BufRt × (ℕ × ℕ) → Memory.State → Prop
  | (rt, (cur, _)), s =>
    rt.Valid w ∧
    cur < rt.maxNodes ∧
    s.mem (rt.base + rt.hdrNA) < rt.maxNodes

/-- One character-allocation step of `bufEnsurePath`. -/
def bufEnsureStepProg : BufRt × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (rt, (cur, r_cur)) => do
    let ch ← pure (r_cur &&& rt.maskBChar)
    let idx ← pure (cur * rt.powBChar + ch)
    let nxt ← readPackedGenProg (((rt.base, rt.offChild), (rt.gBits, rt.w)), idx)
    let r_nxt ← pure (r_cur >>> rt.bChar)
    if nxt = 0 then
      bufAllocNodeRtProg ((rt, (cur, ch)), r_nxt)
    else
      pure (nxt, r_nxt)

private theorem memoryCost_bufEnsureStepProg_pos (p : BufRt × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (bufEnsureStepProg p) s := by
  rcases p with ⟨rt, ⟨cur, r_cur⟩⟩
  unfold bufEnsureStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  rw [memoryCost_bind, memoryCost_readPackedGen]
  omega

private theorem memoryCost_bufEnsureStepProg_le (p : BufRt × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (bufEnsureStepProg p) s ≤ 20 := by
  rcases p with ⟨rt, ⟨cur, r_cur⟩⟩
  unfold bufEnsureStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  rw [memoryCost_bind, memoryCost_readPackedGen]
  split_ifs <;> simp [memoryCost_bufAllocNodeRtProg]

private theorem realizesBounded_bufEnsureStep :
    RealizesBounded .exact bufEnsureStepProg
      (WordEncoding.encode (α := BufRt × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      BufEnsureStepPre
      (fun _ _ => 0) := by
  unfold bufEnsureStepProg
  have hrp := realizesBounded_readPackedGen
  have han := realizesBounded_bufAllocNodeRt
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨rt, ⟨cur, r_cur⟩⟩
    obtain ⟨hv, hcur, hna_lt⟩ := h
    obtain ⟨hch_lt, hfit, hsafe⟩ := rt_child_step_safe hv hcur r_cur
    simp only [hcs] at *
    first
    | exact hfit
    | exact hsafe
    | exact ⟨hv, hcur, hch_lt, hna_lt⟩

/-- Parameter-free wrapper for `iterate bufEnsureStepProg`. -/
def bufEnsureLoopGenProg :
    (BufRt × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((rt, x), rem) => iterate bufEnsureStepProg rt rem x

theorem realizesBounded_bufEnsureLoopGen :
    RealizesBounded .exact bufEnsureLoopGenProg
      (WordEncoding.encode (α := (BufRt × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((rt, x), rem) s => iterationSafe bufEnsureStepProg BufEnsureStepPre w rt rem x s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀
    (WordEncoding.encode (α := BufRt))
    (WordEncoding.encode (α := ℕ × ℕ))
    realizesBounded_bufEnsureStep
    memoryCost_bufEnsureStepProg_pos

private theorem bufEnsureStep_exec {w cu rc : ℕ} {rt : BufRt} {trk : BufTrie} {t : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep trk t.mem) (hcu_max : cu < rt.maxNodes) :
    let ch := rc % 2 ^ rt.bChar
    let next : Memory.Prog (ℕ × ℕ) := if trk.trieChild cu ch = 0 then
        bufAllocNodeRtProg ((rt, (cu, ch)), rc / 2 ^ rt.bChar)
      else pure (trk.trieChild cu ch, rc / 2 ^ rt.bChar)
    (Memory.spec 0).clientState t (bufEnsureStepProg (rt, (cu, rc))) =
      (Memory.spec 0).clientState t next ∧
    (Memory.spec 0).clientResult t (bufEnsureStepProg (rt, (cu, rc))) =
      (Memory.spec 0).clientResult t next ∧
    (ValidProg w rt.endAddr t next →
      ValidProg w rt.endAddr t (bufEnsureStepProg (rt, (cu, rc)))) ∧
    (Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
        (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) t next →
      Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
        (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) t (bufEnsureStepProg (rt, (cu, rc)))) := by
  obtain rfl := hv.hwEq
  have hw := hv.hw_pos
  have hch_lt : rc % 2 ^ rt.bChar < rt.powBChar :=
    lt_of_lt_of_eq (Nat.mod_lt _ (Nat.two_pow_pos rt.bChar)) hv.hpowBChar.symm
  have hch_eq : rc &&& rt.maskBChar = rc % 2 ^ rt.bChar := by
    rw [hv.hmaskBChar, Nat.and_two_pow_sub_one_eq_mod]
  have hr : rc >>> rt.bChar = rc / 2 ^ rt.bChar := Nat.shiftRight_eq_div_pow _ _
  have hidx : cu * rt.powBChar + (rc &&& rt.maskBChar) = cu * rt.powBChar + rc % 2 ^ rt.bChar := by
    rw [hch_eq]
  have hnxt : readPacked (rt.base + rt.offChild) rt.gBits rt.w t.mem
      (cu * rt.powBChar + (rc &&& rt.maskBChar)) = trk.trieChild cu (rc % 2 ^ rt.bChar) := by
    rw [hidx]
    exact hrep.2.2.2.2.1 cu hcu_max _ hch_lt
  have hidxC := hidx.symm ▸ mul_add_lt_mul_bound hcu_max hch_lt
  dsimp only [bufEnsureStepProg]
  simp only [pure_bind]
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [clientState_bind, clientState_readPackedGen, clientResult_readPackedGen, hnxt, hch_eq, hr]
  · rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen, hnxt, hch_eq, hr]
  · refine validProg_bind (validProg_readPacked (s := t) hw hidxC hv.child_seg_le_end) ?_
    rw [clientState_readPackedGen, clientResult_readPackedGen, hnxt, hch_eq, hr]
    exact h
  · simp only [← PFunctor.FreeM.bind_eq_bind]
    refine Memory.RWConfined.bind_same
      ((rwConfined_readPackedGen (s := t) (N := rt.childEntries) hw hidxC
        (R := rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) (fun _ ha => Or.inl (Or.inr ha))).mono
        Set.Subset.rfl (Set.empty_subset _)) ?_
    rw [clientState_readPackedGen, clientResult_readPackedGen, hnxt, hch_eq, hr]
    exact h

private theorem bufEnsureStep_spec {w rem k r_cur cur : ℕ} {rt : BufRt}
    {tr trk : BufTrie} {s t : Memory.State} {cu rc : ℕ}
    (hv : rt.Valid w) (hk : k < rem)
    (hrep : rt.MemRep trk t.mem) (halloc : 1 ≤ trk.nodeAlloc)
    (hna_rem : trk.nodeAlloc + (rem - k) ≤ rt.maxNodes) (hcu : cu < trk.nodeAlloc)
    (hchild_lt : ∀ v ch, trk.trieChild v ch < trk.nodeAlloc)
    (hli_ia : ∀ w' < trk.nodeAlloc, trk.nodeLeafItem w' ≤ trk.itemAlloc)
    (hia : trk.itemAlloc = tr.itemAlloc) (hfr : t.frontier = s.frontier)
    (hpath : bufEnsurePath rt.bChar r_cur rem 0 tr cur =
      bufEnsurePath rt.bChar rc (rem - k) 0 trk cu) :
    BufEnsureStepPre w (rt, (cu, rc)) t ∧
    Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) t (bufEnsureStepProg (rt, (cu, rc))) ∧
    ValidProg w rt.endAddr t (bufEnsureStepProg (rt, (cu, rc))) ∧
    ∃ trk',
      rt.MemRep trk' ((Memory.spec 0).clientState t (bufEnsureStepProg (rt, (cu, rc)))).mem ∧
      1 ≤ trk'.nodeAlloc ∧
      trk'.nodeAlloc + (rem - (k + 1)) ≤ rt.maxNodes ∧
      ((Memory.spec 0).clientResult t (bufEnsureStepProg (rt, (cu, rc)))).1 < trk'.nodeAlloc ∧
      (∀ v ch, trk'.trieChild v ch < trk'.nodeAlloc) ∧
      (∀ w' < trk'.nodeAlloc, trk'.nodeLeafItem w' ≤ trk'.itemAlloc) ∧
      trk'.itemAlloc = tr.itemAlloc ∧
      ((Memory.spec 0).clientState t (bufEnsureStepProg (rt, (cu, rc)))).frontier = s.frontier ∧
      bufEnsurePath rt.bChar r_cur rem 0 tr cur =
        bufEnsurePath rt.bChar
          ((Memory.spec 0).clientResult t (bufEnsureStepProg (rt, (cu, rc)))).2
          (rem - (k + 1)) 0 trk'
          ((Memory.spec 0).clientResult t (bufEnsureStepProg (rt, (cu, rc)))).1 := by
  have hu_lt : trk.nodeAlloc < rt.maxNodes := by omega
  have hcu_max : cu < rt.maxNodes := hcu.trans hu_lt
  set ch := rc % 2 ^ rt.bChar with hch_def
  have hch_lt : ch < rt.powBChar :=
    lt_of_lt_of_eq (Nat.mod_lt _ (Nat.two_pow_pos rt.bChar)) hv.hpowBChar.symm
  obtain ⟨hst, hres, hvp, hrw⟩ := bufEnsureStep_exec hv hrep hcu_max (rc := rc)
  refine ⟨⟨hv, hcu_max, hrep.2.2.1 ▸ hu_lt⟩, ?_⟩
  rw [hst, hres]
  rw [show rem - k = rem - (k + 1) + 1 by omega] at hpath
  dsimp only [bufEnsurePath] at hpath
  rw [laneGet_zero_eq_mod, ← hch_def] at hpath
  by_cases hn0 : trk.trieChild cu ch = 0
  · rw [ite_eq_left hn0, bufEnsurePath_add_off] at hpath
    obtain ⟨hfr_a, hres_a, hvp_a, hrep_a, hrw_a⟩ :=
      bufAllocNodeRtProg_spec hv hrep hu_lt hcu hch_lt (r_nxt := rc / 2 ^ rt.bChar) (s := t)
    have hnext : (if trk.trieChild cu ch = 0 then
        bufAllocNodeRtProg ((rt, (cu, ch)), rc / 2 ^ rt.bChar)
      else pure (trk.trieChild cu ch, rc / 2 ^ rt.bChar)) =
        bufAllocNodeRtProg ((rt, (cu, ch)), rc / 2 ^ rt.bChar) := ite_eq_left hn0
    rw [hnext] at hvp hrw ⊢
    rw [hres_a]
    set u := trk.nodeAlloc
    set tr_step : BufTrie :=
      { trk with
        nodeAlloc := u + 1
        trieChild := Function.update trk.trieChild cu (Function.update (trk.trieChild cu) ch u)
        nodeParent := Function.update trk.nodeParent u cu
        nodeChar := Function.update trk.nodeChar u ch
        nodeLeafItem := Function.update trk.nodeLeafItem u 0 }
    refine ⟨hrw hrw_a, hvp hvp_a, tr_step, hrep_a, Nat.le_add_left 1 u,
      by
        dsimp only [tr_step]
        omega,
      Nat.lt_succ_self u, fun v c' => ?_, fun w' hw' => ?_, hia, hfr_a.trans hfr, hpath⟩
    · dsimp only [tr_step]
      rcases eq_or_ne v cu with rfl | hne
      · rcases eq_or_ne c' ch with rfl | hne'
        · simp
        · simp [hne', (hchild_lt v c').trans (Nat.lt_succ_self u)]
      · simp [hne, (hchild_lt v c').trans (Nat.lt_succ_self u)]
    · dsimp only [tr_step] at hw' ⊢
      simp only [Function.update_apply]
      split_ifs with hwu
      · exact Nat.zero_le _
      · exact hli_ia w' (by omega)
  · rw [ite_eq_right hn0, bufEnsurePath_add_off] at hpath
    have hnext : (if trk.trieChild cu ch = 0 then
        bufAllocNodeRtProg ((rt, (cu, ch)), rc / 2 ^ rt.bChar)
      else pure (trk.trieChild cu ch, rc / 2 ^ rt.bChar)) =
        pure (trk.trieChild cu ch, rc / 2 ^ rt.bChar) := ite_eq_right hn0
    rw [hnext] at hvp hrw ⊢
    exact ⟨hrw (Memory.RWConfined.pure _), hvp (validProg_pure _), trk, hrep, halloc, by omega,
      hchild_lt cu ch, hchild_lt, hli_ia, hia, hfr, hpath⟩

theorem bufEnsureLoop_spec {w : ℕ} {rt : BufRt} (hv : rt.Valid w) :
    ∀ rem (tr : BufTrie) (cur r_cur : ℕ) (s : Memory.State),
      rt.MemRep tr s.mem →
      1 ≤ tr.nodeAlloc →
      tr.nodeAlloc + rem ≤ rt.maxNodes →
      cur < tr.nodeAlloc →
      (∀ v ch, tr.trieChild v ch < tr.nodeAlloc) →
      (∀ w' < tr.nodeAlloc, tr.nodeLeafItem w' ≤ tr.itemAlloc) →
      let prog := bufEnsureLoopGenProg ((rt, (cur, r_cur)), rem)
      let pPure := bufEnsurePath rt.bChar r_cur rem 0 tr cur
      let tr1 := pPure.1
      let leaf := pPure.2
      let s1 := (Memory.spec 0).clientState s prog
      iterationSafe bufEnsureStepProg BufEnsureStepPre w rt rem (cur, r_cur) s ∧
      s1.frontier = s.frontier ∧
      ((Memory.spec 0).clientResult s prog).1 = leaf ∧
      memoryCost prog s ≤ 20 * rem ∧
      ValidProg w rt.endAddr s prog ∧
      rt.MemRep tr1 s1.mem ∧
      Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
        (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s prog ∧
      leaf < tr1.nodeAlloc ∧
      tr1.itemAlloc = tr.itemAlloc ∧
      tr1.nodeLeafItem leaf ≤ tr1.itemAlloc := by
  intro rem tr cur r_cur s hrep halloc hna_rem hcur hchild_lt hli_ia
  let inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun k a t => ∃ trk : BufTrie,
    rt.MemRep trk t.mem ∧ 1 ≤ trk.nodeAlloc ∧
    trk.nodeAlloc + (rem - k) ≤ rt.maxNodes ∧ a.1 < trk.nodeAlloc ∧
    (∀ v ch, trk.trieChild v ch < trk.nodeAlloc) ∧
    (∀ w' < trk.nodeAlloc, trk.nodeLeafItem w' ≤ trk.itemAlloc) ∧
    trk.itemAlloc = tr.itemAlloc ∧ t.frontier = s.frontier ∧
    bufEnsurePath rt.bChar r_cur rem 0 tr cur = bufEnsurePath rt.bChar a.2 (rem - k) 0 trk a.1
  have hstep : ∀ k < rem, ∀ a t, inv k a t →
      BufEnsureStepPre w (rt, a) t ∧
      Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
        (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) t (bufEnsureStepProg (rt, a)) ∧
      ValidProg w rt.endAddr t (bufEnsureStepProg (rt, a)) ∧
      inv (k + 1) ((Memory.spec 0).clientResult t (bufEnsureStepProg (rt, a)))
        ((Memory.spec 0).clientState t (bufEnsureStepProg (rt, a))) := by
    rintro k hk ⟨cu, rc⟩ t ⟨trk, hrepk, hallock, hna_k, hcu, hck, hlik, hiak, hfrk, hpk⟩
    obtain ⟨hpre, hrw_s, hvp_s, trk', hrep', halloc', hna', hlt', hck', hlik', hiak', hfr', hp'⟩ :=
      bufEnsureStep_spec hv hk hrepk hallock hna_k hcu hck hlik hiak hfrk hpk
    exact ⟨hpre, hrw_s, hvp_s, trk', hrep', halloc', hna', hlt', hck', hlik', hiak', hfr', hp'⟩
  have hrw : Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s (bufEnsureLoopGenProg ((rt, (cur, r_cur)), rem)) :=
    Memory.RWConfined.iterate inv
      ⟨tr, hrep, halloc, hna_rem, hcur, hchild_lt, hli_ia, rfl, rfl, rfl⟩
      fun k hk a t hi => ⟨(hstep k hk a t hi).2.1, (hstep k hk a t hi).2.2.2⟩
  obtain ⟨hsafe, hvp, trf, hrepf, -, -, hlt, -, hlif, hiaf, hfrf, hpathf⟩ :=
    validProg_iterate_of_inv inv
      (fun k hk a t hi => ⟨(hstep k hk a t hi).1, (hstep k hk a t hi).2.2⟩)
      (a := (cur, r_cur)) ⟨tr, hrep, halloc, hna_rem, hcur, hchild_lt, hli_ia, rfl, rfl, rfl⟩
  rw [Nat.sub_self] at hpathf
  rw [hpathf]
  exact ⟨hsafe, hfrf, rfl, memoryCost_iterate_le_of _ 20 rt
    (fun a => memoryCost_bufEnsureStepProg_le (rt, a)) rem _ s, hvp, hrepf, hrw, hlt, hiaf,
    hlif _ hlt⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
