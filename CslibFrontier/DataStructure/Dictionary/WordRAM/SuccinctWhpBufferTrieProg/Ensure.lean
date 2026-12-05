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
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Helpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Tables
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
import CslibFrontier.Tactic.Realize

/-!
# Internal Path-Allocation Loop (`bufEnsureLoopGenProg`)

Internal node-allocating path builder shared privately with `Insert`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufEnsureLoopGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_bufEnsureLoopGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufEnsureLoop_spec`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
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
  writePackedGenProg ((((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idx0), d.2.1)
  writePackedGenProg ((((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idx1), d.2.2)
  writePackedGenProg ((((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idx2), zero_v)

private theorem realizes_bufAllocMetaRt :
    Realizes .exact bufAllocMetaRtProg
      (WordEncoding.encode (α := (BufRt × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => BufRtEnvGen w d.1.1 ∧ d.1.2 < brMaxNodes d.1.1)
      (fun _ _ => 0) := by
  unfold bufAllocMetaRtProg
  have hwp := realizes_writePackedGen
  realize
  all_goals
    rcases d with ⟨⟨rt, u⟩, ⟨cur, ch⟩⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hu⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    dsimp only [mkBufRt, brMaxNodes] at hu ⊢
    obtain ⟨_, _, _, _, htm_le, _⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have h6mt : 6 * maxTrieNodesWhp c n_max ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans htm_le
    first
    | exact henv.fits_of_le_n_max (by omega)
    | exact rt_meta_safe henv hep (by omega)

/-- Allocate one missing child node `u := nodeAlloc` along `(cur, ch)`
(`d = ((rt, (cur, ch)), r_nxt)`). -/
@[irreducible] private def bufAllocNodeRtProg
    (d : (BufRt × (ℕ × ℕ)) × ℕ) : Memory.Prog (ℕ × ℕ) := do
  let rt := d.1.1
  let cur ← pure d.1.2.1
  let ch ← pure d.1.2.2
  let addrNA ← pure (brBase rt + brHdrNA rt)
  let u ← Memory.read addrNA
  let u1 ← pure (u + 1)
  Memory.write addrNA u1
  let idxC ← pure (cur * brPowBChar rt + ch)
  writePackedGenProg ((((brBase rt, brOffChild rt), (brGBits rt, brW rt)), idxC), u)
  bufAllocMetaRtProg ((rt, u), (cur, ch))
  pure (u, d.2)

private theorem memoryCost_bufAllocNodeRtProg (d : (BufRt × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (bufAllocNodeRtProg d) s = 18 := by
  unfold bufAllocNodeRtProg bufAllocMetaRtProg
  simp only [pure_bind, memoryCost_bind', memoryCost_memRead_and_write.1,
    memoryCost_memRead_and_write.2, memoryCost_writePackedGen, memoryCost_pure]

/-- Precondition for `bufAllocNodeRtProg`. -/
private def BufAllocNodePre (w : ℕ) (d : (BufRt × (ℕ × ℕ)) × ℕ) (s : Memory.State) : Prop :=
  BufRtEnvGen w d.1.1 ∧
  d.1.2.1 < brMaxNodes d.1.1 ∧
  d.1.2.2 < brPowBChar d.1.1 ∧
  s.mem (brBase d.1.1 + brHdrNA d.1.1) < brMaxNodes d.1.1

private theorem realizes_bufAllocNodeRt :
    Realizes .exact bufAllocNodeRtProg
      (WordEncoding.encode (α := (BufRt × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      BufAllocNodePre
      (fun _ _ => 0) := by
  unfold bufAllocNodeRtProg
  have hwp := realizes_writePackedGen
  have ham := realizes_bufAllocMetaRt
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  have hcr_r : ∀ a s', (Memory.spec 0).clientResult s' (Memory.read a) = s'.mem a := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨⟨rt, ⟨cur, ch⟩⟩, r_nxt⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hcur, hch, hu_lt⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    dsimp only [mkBufRt, brMaxNodes, brPowBChar, brBase, brHdrNA] at hcur hch hu_lt
    have hmt_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.1
    obtain ⟨_, _, _, htc_le, _, _⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have htc_n : trieChildEntriesWhp c n_max ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans htc_le
    have hna32 : brHdrNA (mkBufRt c U V w n_max base ep) < 32 :=
      (rt_disj_le c U V w n_max base ep hep).hdrNA_lt
    have hidx_lt : cur * 2 ^ bCharWhp n_max + ch < trieChildEntriesWhp c n_max :=
      mul_add_lt_mul_bound hcur hch
    simp only [hcs_r, hcr_r] at *
    first
    | exact henv.fits_hdr_addr hna32
    | exact henv.fits_of_le_n_max (by dsimp [mkBufRt, brBase, brHdrNA, brPowBChar] at *; omega)
    | exact rt_child_safe henv hep hidx_lt
    | exact ⟨c, U, V, w, n_max, base, ep, henv, hep, rfl⟩
    | (dsimp only [mkBufRt, brBase, brHdrNA, brMaxNodes] at *; omega)

private theorem bufAllocNodeRtProg_spec {c U V w n_max base ep cur ch r_nxt : ℕ}
    {tr : BufTrie} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hrep : BufTrieMemRep base c U V w n_max ep tr s.mem)
    (_halloc : 1 ≤ tr.nodeAlloc)
    (hu_lt : tr.nodeAlloc < maxTrieNodesWhp c n_max)
    (hcur : cur < tr.nodeAlloc) (hch : ch < 2 ^ bCharWhp n_max) :
    let rt := mkBufRt c U V w n_max base ep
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
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BufTrieMemRep base c U V w n_max ep tr1 s'.mem ∧
    BufEpFrame base c U V w n_max ep s.mem s'.mem := by
  have hth := henv.2.2.2.1
  have hw := henv.2.1
  have hgk := globalPtrBits_le_of_lt_pow henv.2.2.2.2.1 henv.2.2.2.2.2.1
  set rt := mkBufRt c U V w n_max base ep
  have hd : BufRtDisj c w n_max rt := rt_disj_le c U V w n_max base ep hep
  obtain ⟨hna_lt_sp, -, hc_seg, hm_seg, -⟩ : BufRtSegLe c U V w n_max base rt :=
    rt_seg_le c U V w n_max base ep hep
  obtain ⟨-, -, -, -, -, hmt_lt, -, hpbc_lt⟩ := large_bounds_lt_n_max hth
  obtain ⟨-, hia, -, -, -, hpar, hlf, hit⟩ := bufTrieMemRep_iff_rt.mp hrep
  have hT := BufTables.of_rep hrep
  set u := tr.nodeAlloc
  have hcur_max : cur < maxTrieNodesWhp c n_max := hcur.trans hu_lt
  have hidxC := child_idx_lt hcur_max hch
  have hi0 : 4 * u < 6 * maxTrieNodesWhp c n_max := by omega
  have hi1 : 4 * u + 1 < 6 * maxTrieNodesWhp c n_max := by omega
  have hi2 : 4 * u + 2 < 6 * maxTrieNodesWhp c n_max := by omega
  have hu_g : u < 2 ^ globalPtrBits n_max := lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  have hcur_g : cur < 2 ^ globalPtrBits n_max := lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  have hch_g : ch < 2 ^ globalPtrBits n_max := lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  have hstep : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (bufAllocNodeRtProg ((rt, (cur, ch)), r_nxt))
      { mem := writePacked (base + brOffMeta rt) (globalPtrBits n_max) w
          (writePacked (base + brOffMeta rt) (globalPtrBits n_max) w
            (writePacked (base + brOffMeta rt) (globalPtrBits n_max) w
              (writePacked (base + brOffChild rt) (globalPtrBits n_max) w
                (Function.update s.mem (base + brHdrNA rt) (u + 1))
                (cur * 2 ^ bCharWhp n_max + ch) u) (4 * u) cur) (4 * u + 1) ch) (4 * u + 2) 0,
        frontier := s.frontier } (u, r_nxt) 18 := by
    unfold bufAllocNodeRtProg bufAllocMetaRtProg
    simp only [pure_bind]
    exact .mono ((CostBoundedStep.memRead hna_lt_sp hT.hdrNA_eq).bind
      ((CostBoundedStep.memWrite hna_lt_sp (henv.fits_of_le_n_max (by omega))).bind
      ((CostBoundedStep.writePackedGen hw hgk hidxC hc_seg).bind
      (((CostBoundedStep.writePackedGen hw hgk hi0 hm_seg).bind
        ((CostBoundedStep.writePackedGen hw hgk hi1 hm_seg).bind
          (CostBoundedStep.writePackedGen hw hgk hi2 hm_seg))).bind (.pure _ _)))))
  dsimp only
  rw [hstep.clientState_eq]
  refine ⟨rfl, hstep.clientResult_eq, hstep.validProg, ?_,
    (((bufEpFrame_write_hdrNA hw hep).trans (bufEpFrame_writeChild hw hep hidxC)).trans
      (bufEpFrame_writeMeta hw hep hi0)).trans
      ((bufEpFrame_writeMeta hw hep hi1).trans (bufEpFrame_writeMeta hw hep hi2))⟩
  -- Drop the layout facts so the `omega` calls on the table case splits below stay cheap.
  clear hstep hna_lt_sp hc_seg hm_seg hmt_lt hpbc_lt
  refine BufTables.bufTrieMemRep (((((hT.writeHdrNA hd hw (u + 1)).writeChild hd hw hcur_max hch
    hu_g).writeMeta hd hw hi0 hcur_g).writeMeta hd hw hi1 hch_g).writeMeta hd hw hi2
    (Nat.two_pow_pos _)) (show u + 1 ≤ _ by omega) hia (fun _ _ _ _ => rfl)
    (fun v hv1 hv => ?_) (fun v hv => ?_) hit
  -- Node `u` is the new one; every older node keeps its parent, character and leaf entries.
  · obtain hv | rfl := Nat.lt_succ_iff_lt_or_eq.mp hv
    · have := hpar v hv1 hv
      simp only [Function.update_apply]
      split_ifs <;> omega
    · simp only [Function.update_apply]
      split_ifs <;> omega
  · obtain hv | rfl := Nat.lt_succ_iff_lt_or_eq.mp hv
    · have := hlf v hv
      simp only [Function.update_apply]
      split_ifs <;> omega
    · simp only [Function.update_apply]
      split_ifs <;> omega

/-- Precondition for one step of `bufEnsurePath` (`p = (rt, (cur, r_cur))`). -/
def BufEnsureStepPre (w : ℕ) : BufRt × (ℕ × ℕ) → Memory.State → Prop
  | (rt, (cur, _)), s =>
    BufRtEnvGen w rt ∧
    cur < brMaxNodes rt ∧
    s.mem (brBase rt + brHdrNA rt) < brMaxNodes rt

/-- One character-allocation step of `bufEnsurePath`. -/
def bufEnsureStepProg : BufRt × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (rt, (cur, r_cur)) => do
    let ch ← pure (r_cur &&& brMaskBChar rt)
    let idx ← pure (cur * brPowBChar rt + ch)
    let nxt ← readPackedGenProg (((brBase rt, brOffChild rt), (brGBits rt, brW rt)), idx)
    let r_nxt ← pure (r_cur >>> brBChar rt)
    if nxt = 0 then
      bufAllocNodeRtProg ((rt, (cur, ch)), r_nxt)
    else
      pure (nxt, r_nxt)

private theorem memoryCost_bufEnsureStepProg_pos (p : BufRt × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (bufEnsureStepProg p) s := by
  unfold bufEnsureStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  rw [memoryCost_bind, memoryCost_readPackedGen]
  omega

private theorem memoryCost_bufEnsureStepProg_le (p : BufRt × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (bufEnsureStepProg p) s ≤ 20 := by
  unfold bufEnsureStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  rw [memoryCost_bind, memoryCost_readPackedGen]
  split_ifs <;> simp [memoryCost_bufAllocNodeRtProg]

private theorem realizes_bufEnsureStep :
    Realizes .exact bufEnsureStepProg
      (WordEncoding.encode (α := BufRt × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      BufEnsureStepPre
      (fun _ _ => 0) := by
  unfold bufEnsureStepProg
  have hrp := realizesBounded_readPackedGen.toRealizes
  have han := realizes_bufAllocNodeRt
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨rt, ⟨cur, r_cur⟩⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hcur, hna_lt⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    dsimp only [mkBufRt, brMaxNodes] at hcur
    obtain ⟨_, _, _, htc_le, _, _⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have htc_n : trieChildEntriesWhp c n_max ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans htc_le
    have hch_lt : r_cur &&& (2 ^ bCharWhp n_max - 1) < 2 ^ bCharWhp n_max := by
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hidx_lt : cur * 2 ^ bCharWhp n_max + (r_cur &&& (2 ^ bCharWhp n_max - 1)) <
        trieChildEntriesWhp c n_max := mul_add_lt_mul_bound hcur hch_lt
    first
    | exact rt_child_safe henv hep hidx_lt
    | (dsimp only [mkBufRt, brMaxNodes, brMaskBChar, brPowBChar, brBChar, brBase, brOffChild,
         brGBits, brW] at hna_lt ⊢
       simp only [hcs] at *
       first
       | exact henv.fits_of_le_n_max (hidx_lt.le.trans htc_n)
       | exact ⟨⟨c, U, V, w, n_max, base, ep, henv, hep, rfl⟩, hcur, hch_lt, hna_lt⟩)

/-- Parameter-free wrapper for `iterate bufEnsureStepProg`. -/
def bufEnsureLoopGenProg :
    (BufRt × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((rt, x), rem) => iterate bufEnsureStepProg rt rem x

theorem realizes_bufEnsureLoopGen :
    Realizes .exact bufEnsureLoopGenProg
      (WordEncoding.encode (α := (BufRt × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((rt, x), rem) s => iterationSafe bufEnsureStepProg BufEnsureStepPre w rt rem x s)
      (fun _ _ => 0) :=
  Realizes.iterate₀
    (WordEncoding.encode (α := BufRt))
    (WordEncoding.encode (α := ℕ × ℕ))
    realizes_bufEnsureStep
    memoryCost_bufEnsureStepProg_pos

theorem bufEnsureLoop_spec {c U V w n_max base ep : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1) :
    let rt := mkBufRt c U V w n_max base ep
    ∀ rem (tr : BufTrie) (cur r_cur : ℕ) (s : Memory.State),
      BufTrieMemRep base c U V w n_max ep tr s.mem →
      1 ≤ tr.nodeAlloc →
      tr.nodeAlloc + rem ≤ maxTrieNodesWhp c n_max →
      cur < tr.nodeAlloc →
      (∀ v ch, tr.trieChild v ch < tr.nodeAlloc) →
      (∀ w' < tr.nodeAlloc, tr.nodeLeafItem w' ≤ tr.itemAlloc) →
      let prog := bufEnsureLoopGenProg ((rt, (cur, r_cur)), rem)
      let pPure := bufEnsurePath (bCharWhp n_max) r_cur rem 0 tr cur
      let tr1 := pPure.1
      let leaf := pPure.2
      let s1 := (Memory.spec 0).clientState s prog
      iterationSafe bufEnsureStepProg BufEnsureStepPre w rt rem (cur, r_cur) s ∧
      s1.frontier = s.frontier ∧
      ((Memory.spec 0).clientResult s prog).1 = leaf ∧
      memoryCost prog s ≤ 20 * rem ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      BufTrieMemRep base c U V w n_max ep tr1 s1.mem ∧
      BufEpFrame base c U V w n_max ep s.mem s1.mem ∧
      leaf < tr1.nodeAlloc ∧
      tr1.itemAlloc = tr.itemAlloc ∧
      tr1.nodeLeafItem leaf ≤ tr1.itemAlloc := by
  intro rt rem tr cur r_cur s hrep halloc hna_rem hcur hchild_lt hli_ia
  have hw := henv.2.1
  have hc_seg := (rt_seg_le c U V w n_max base ep hep).child_le
  -- After `k` steps memory represents a trie `trk` with room for the remaining `rem - k`
  -- allocations, and the rest of the path from `trk` ends where the whole path from `tr` does.
  let inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun k a t => ∃ trk : BufTrie,
    BufTrieMemRep base c U V w n_max ep trk t.mem ∧ 1 ≤ trk.nodeAlloc ∧
    trk.nodeAlloc + (rem - k) ≤ maxTrieNodesWhp c n_max ∧ a.1 < trk.nodeAlloc ∧
    (∀ v ch, trk.trieChild v ch < trk.nodeAlloc) ∧
    (∀ w' < trk.nodeAlloc, trk.nodeLeafItem w' ≤ trk.itemAlloc) ∧
    trk.itemAlloc = tr.itemAlloc ∧ t.frontier = s.frontier ∧
    BufEpFrame base c U V w n_max ep s.mem t.mem ∧
    bufEnsurePath (bCharWhp n_max) r_cur rem 0 tr cur =
      bufEnsurePath (bCharWhp n_max) a.2 (rem - k) 0 trk a.1
  have hstep : ∀ k < rem, ∀ a t, inv k a t →
      BufEnsureStepPre w (rt, a) t ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) t (bufEnsureStepProg (rt, a)) ∧
      inv (k + 1) ((Memory.spec 0).clientResult t (bufEnsureStepProg (rt, a)))
        ((Memory.spec 0).clientState t (bufEnsureStepProg (rt, a))) := by
    rintro k hk ⟨cu, rc⟩ t
      ⟨trk, hrep, halloc, hna_rem, hcu, hchild_lt, hli_ia, hia, hfr, hbfr, hpath⟩
    dsimp only at hcu hpath
    have hu_lt : trk.nodeAlloc < maxTrieNodesWhp c n_max := by omega
    have hcu_max : cu < maxTrieNodesWhp c n_max := hcu.trans hu_lt
    have hmem_na : t.mem (brBase rt + brHdrNA rt) = trk.nodeAlloc := by
      have h := hrep.2.2.1; rcases hep with rfl | rfl <;> exact h
    set ch := rc % 2 ^ bCharWhp n_max with hch_def
    have hch_lt : ch < 2 ^ bCharWhp n_max := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hch_eq : rc &&& brMaskBChar rt = ch := Nat.and_two_pow_sub_one_eq_mod rc _
    have hr : rc >>> brBChar rt = rc / 2 ^ bCharWhp n_max := Nat.shiftRight_eq_div_pow _ _
    have hidx : cu * brPowBChar rt + (rc &&& brMaskBChar rt) = cu * 2 ^ bCharWhp n_max + ch := by
      rw [hch_eq]; rfl
    have hnxt : readPacked (brBase rt + brOffChild rt) (brGBits rt) (brW rt) t.mem
        (cu * brPowBChar rt + (rc &&& brMaskBChar rt)) = trk.trieChild cu ch := by
      rw [hidx]
      have hc := hrep.2.2.2.2.1 cu hcu_max ch hch_lt
      rcases hep with rfl | rfl <;> exact hc
    -- After its read, the step runs `next`.
    let next : Memory.Prog (ℕ × ℕ) := if trk.trieChild cu ch = 0 then
        bufAllocNodeRtProg ((rt, (cu, ch)), rc / 2 ^ bCharWhp n_max)
      else pure (trk.trieChild cu ch, rc / 2 ^ bCharWhp n_max)
    have hst : (Memory.spec 0).clientState t (bufEnsureStepProg (rt, (cu, rc))) =
        (Memory.spec 0).clientState t next := by
      dsimp only [bufEnsureStepProg]
      simp only [pure_bind]
      rw [clientState_bind, clientState_readPackedGen, clientResult_readPackedGen, hnxt, hch_eq,
        hr]
    have hres : (Memory.spec 0).clientResult t (bufEnsureStepProg (rt, (cu, rc))) =
        (Memory.spec 0).clientResult t next := by
      dsimp only [bufEnsureStepProg]
      simp only [pure_bind]
      rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen, hnxt, hch_eq,
        hr]
    have hvp : ValidProg w (base + largeSpaceWhp c U V w n_max) t next →
        ValidProg w (base + largeSpaceWhp c U V w n_max) t (bufEnsureStepProg (rt, (cu, rc))) := by
      intro h
      dsimp only [bufEnsureStepProg]
      simp only [pure_bind]
      refine validProg_bind (validProg_readPacked hw
        (hidx.symm ▸ mul_add_lt_mul_bound hcu_max hch_lt) hc_seg) ?_
      rw [clientState_readPackedGen, clientResult_readPackedGen, hnxt, hch_eq, hr]
      exact h
    refine ⟨⟨⟨c, U, V, w, n_max, base, ep, henv, hep, rfl⟩, hcu_max, hmem_na ▸ hu_lt⟩, ?_⟩
    rw [hst, hres]
    rw [show rem - k = rem - (k + 1) + 1 by omega] at hpath
    dsimp only [bufEnsurePath] at hpath
    rw [laneGet_zero_eq_mod, ← hch_def] at hpath
    by_cases hn0 : trk.trieChild cu ch = 0
    · rw [ite_eq_left hn0, bufEnsurePath_add_off] at hpath
      obtain ⟨hfr_a, hres_a, hvp_a, hrep_a, hbfr_a⟩ := bufAllocNodeRtProg_spec henv hep hrep halloc
        hu_lt hcu hch_lt (r_nxt := rc / 2 ^ bCharWhp n_max) (s := t)
      have hnext : next = bufAllocNodeRtProg ((rt, (cu, ch)), rc / 2 ^ bCharWhp n_max) :=
        ite_eq_left hn0
      rw [hnext] at hvp ⊢
      rw [hres_a]
      set u := trk.nodeAlloc
      set tr_step : BufTrie :=
        { trk with
          nodeAlloc := u + 1
          trieChild := Function.update trk.trieChild cu (Function.update (trk.trieChild cu) ch u)
          nodeParent := Function.update trk.nodeParent u cu
          nodeChar := Function.update trk.nodeChar u ch
          nodeLeafItem := Function.update trk.nodeLeafItem u 0 }
      have hchild_step : ∀ v c', tr_step.trieChild v c' < tr_step.nodeAlloc := by
        intro v c'
        dsimp only [tr_step]
        by_cases hv : v = cu
        · subst hv
          by_cases hc' : c' = ch
          · subst hc'; simp
          · simp only [Function.update_self, Function.update_of_ne hc']
            exact (hchild_lt v c').trans (Nat.lt_succ_self u)
        · simp only [Function.update_of_ne hv]
          exact (hchild_lt v c').trans (Nat.lt_succ_self u)
      have hli_step : ∀ w' < tr_step.nodeAlloc, tr_step.nodeLeafItem w' ≤ tr_step.itemAlloc := by
        intro w' hw'
        dsimp only [tr_step] at hw' ⊢
        by_cases hwu : w' = u
        · subst hwu; simp
        · rw [Function.update_of_ne hwu]
          exact hli_ia w' (by omega)
      exact ⟨hvp hvp_a, tr_step, hrep_a, Nat.le_add_left 1 u, by dsimp only [tr_step]; omega,
        Nat.lt_succ_self u, hchild_step, hli_step, hia, hfr_a.trans hfr, hbfr.trans hbfr_a, hpath⟩
    · rw [ite_eq_right hn0, bufEnsurePath_add_off] at hpath
      have hnext : next = pure (trk.trieChild cu ch, rc / 2 ^ bCharWhp n_max) := ite_eq_right hn0
      rw [hnext] at hvp ⊢
      exact ⟨hvp (validProg_pure _), trk, hrep, halloc, by omega, hchild_lt cu ch, hchild_lt,
        hli_ia, hia, hfr, hbfr, hpath⟩
  obtain ⟨hsafe, hvp, trf, hrepf, -, -, hlt, -, hlif, hiaf, hfrf, hbfrf, hpathf⟩ :=
    validProg_iterate_of_inv inv hstep (a := (cur, r_cur))
      ⟨tr, hrep, halloc, hna_rem, hcur, hchild_lt, hli_ia, rfl, rfl, .refl _, rfl⟩
  rw [Nat.sub_self] at hpathf
  rw [hpathf]
  exact ⟨hsafe, hfrf, rfl, memoryCost_iterate_le_of _ 20 rt
    (fun a => memoryCost_bufEnsureStepProg_le (rt, a)) rem _ s, hvp, hrepf, hbfrf, hlt, hiaf,
    hlif _ hlt⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
