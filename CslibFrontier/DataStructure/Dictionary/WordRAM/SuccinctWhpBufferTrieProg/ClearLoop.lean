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
# Internal Deamortized Trie Clear Loop (`bufClearLoopGenProg`)

Internal `ClearableBufTrie` iterative edge-popping and node-clearing loop consumed privately by
`Clear`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufClearLoopGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_bufClearLoopGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufClearLoop_spec`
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

/-- Clear `trieChild par ch := 0` when `ch < 2 ^ bChar` (`d = (rt, (par, ch))`,
`par < maxNodes`). -/
@[irreducible] private def bufClearEdgeRtProg (d : BufRt × (ℕ × ℕ)) : Memory.Prog Unit := do
  let rt := d.1
  if d.2.2 < brPowBChar rt then
    let idxC ← pure (d.2.1 * brPowBChar rt + d.2.2)
    let zero_v ← pure 0
    writePackedGenProg ((((brBase rt, brOffChild rt), (brGBits rt, brW rt)), idxC), zero_v)
  else
    pure ()

private theorem realizes_bufClearEdgeRt :
    Realizes .exact bufClearEdgeRtProg
      (WordEncoding.encode (α := BufRt × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => BufRtEnvGen w d.1 ∧ d.2.1 < brMaxNodes d.1)
      (fun _ _ => 0) := by
  unfold bufClearEdgeRtProg
  have hwp := realizes_writePackedGen
  realize
  all_goals
    rcases d with ⟨rt, ⟨par, ch⟩⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hpar⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    dsimp only [mkBufRt, brMaxNodes, brPowBChar] at *
    obtain ⟨_, _, _, htc_le, _, _⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have htc_n : trieChildEntriesWhp c n_max ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans htc_le
    first
    | exact henv.fits_of_le_n_max ((child_idx_lt hpar (by omega)).le.trans htc_n)
    | exact rt_child_safe henv hep (child_idx_lt hpar (by omega))

/-- `bufClearEdgeRtProg` clears child entry `(par, ch)` when `ch` is a character, and leaves memory
unchanged otherwise. -/
private theorem bufClearEdgeRtProg_step {c U V w n_max base ep par ch na ia : ℕ}
    {cht : ℕ → ℕ → ℕ} {mdt itt : ℕ → ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hT : BufTables base c w n_max (mkBufRt c U V w n_max base ep) na ia cht mdt itt s.mem)
    (hpar : par < maxTrieNodesWhp c n_max) :
    ∃ mem', CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
        (bufClearEdgeRtProg (mkBufRt c U V w n_max base ep, (par, ch)))
        { mem := mem', frontier := s.frontier } () 4 ∧
      BufEpFrame base c U V w n_max ep s.mem mem' ∧
      BufTables base c w n_max (mkBufRt c U V w n_max base ep) na ia
        (Function.update cht par (Function.update (cht par) ch 0)) mdt itt mem' := by
  have hw := henv.2.1
  have hd := rt_disj_le c U V w n_max base ep hep
  unfold bufClearEdgeRtProg
  simp only [pure_bind]
  by_cases hch : ch < 2 ^ bCharWhp n_max
  · have hidx := child_idx_lt hpar hch
    exact ⟨_, .if_pos hch (CostBoundedStep.writePackedGen hw
        (globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1) hidx
        (rt_seg_le c U V w n_max base ep hep).child_le),
      bufEpFrame_writeChild hw hep hidx, hT.writeChild hd hw hpar hch (Nat.two_pow_pos _)⟩
  · refine ⟨s.mem, .if_neg hch ((CostBoundedStep.pure s ()).mono (Nat.zero_le _)),
      BufEpFrame.refl _, { hT with child_eq := fun u hu c' hc' => ?_ }⟩
    rw [hT.child_eq u hu c' hc']
    rcases eq_or_ne u par with rfl | hne
    · rw [Function.update_self, Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne hne]

/-- Tail writes of `bufClearOne` (`1 < na`, `u = na - 1`): clear `nodeLeafItem u := 0` and update
`(hdrNA, hdrIA) := (u, 0)`. -/
@[irreducible] private def bufClearPopTailRtProg (d : BufRt × ℕ) : Memory.Prog Unit := do
  let rt := d.1
  let idxLI ← pure (4 * d.2 + 2)
  let zero_v ← pure 0
  let addrNA ← pure (brBase rt + brHdrNA rt)
  let addrIA ← pure (brBase rt + brHdrIA rt)
  writePackedGenProg ((((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxLI), zero_v)
  Memory.write addrNA d.2
  Memory.write addrIA zero_v


private theorem realizes_bufClearPopTailRt :
    Realizes .exact bufClearPopTailRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => BufRtEnvGen w d.1 ∧ d.2 < brMaxNodes d.1)
      (fun _ _ => 0) := by
  unfold bufClearPopTailRtProg
  have hwp := realizes_writePackedGen
  realize
  all_goals
    rcases d with ⟨rt, u⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hu⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    dsimp only [mkBufRt, brMaxNodes] at hu ⊢
    obtain ⟨_, _, _, _, htm_le, _⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have h6mt : 6 * maxTrieNodesWhp c n_max ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans htm_le
    obtain ⟨hna32, hia32, _⟩ := rt_disj_le c U V w n_max base ep hep
    first
    | exact henv.fits_hdr_addr hna32
    | exact henv.fits_hdr_addr hia32
    | exact henv.fits_of_le_n_max (by omega)
    | exact rt_meta_safe henv hep (by omega)

/-- Pop branch of `bufClearOne` (`1 < na`, `u = na - 1`). -/
@[irreducible] private def bufClearPopRtProg (d : BufRt × ℕ) : Memory.Prog Unit := do
  let rt := d.1
  let u ← pure d.2
  let idxP ← pure (4 * u)
  let idxC ← pure (4 * u + 1)
  let par ← readPackedGenProg (((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxP)
  let ch ← readPackedGenProg (((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxC)
  bufClearEdgeRtProg (rt, (par, ch))
  bufClearPopTailRtProg (rt, u)


private theorem realizes_bufClearPopRt :
    Realizes .exact bufClearPopRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s => BufRtEnvGen w d.1 ∧ d.2 < brMaxNodes d.1 ∧
        readPacked (brBase d.1 + brOffMeta d.1) (brGBits d.1) (brW d.1) s.mem (4 * d.2) <
          brMaxNodes d.1)
      (fun _ _ => 0) := by
  unfold bufClearPopRtProg
  have hrp := realizes_readPackedGen
  have hce := realizes_bufClearEdgeRt
  have hpt := realizes_bufClearPopTailRt
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨rt, u⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hu, hpar_lt⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    dsimp only [mkBufRt, brMaxNodes] at hu hpar_lt ⊢
    obtain ⟨_, _, _, _, htm_le, _⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have h6mt : 6 * maxTrieNodesWhp c n_max ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans htm_le
    simp only [hcs] at *
    first
    | exact henv.fits_of_le_n_max (by omega)
    | exact rt_meta_safe henv hep (by omega)
    | exact ⟨c, U, V, w, n_max, base, ep, henv, hep, rfl⟩
    | exact hu
    | (simp only [mkBufRt, brMaxNodes, clientResult_readPackedGen] at *; exact hpar_lt)

/-- Root branch of `bufClearOne` (`na ≤ 1`): clear `nodeLeafItem 0 := 0` and set
`(hdrNA, hdrIA) := (1, 0)`. -/
@[irreducible] private def bufClearRootRtProg (rt : BufRt) : Memory.Prog Unit := do
  let two_v ← pure 2
  let one_v ← pure 1
  let zero_v ← pure 0
  let addrNA ← pure (brBase rt + brHdrNA rt)
  let addrIA ← pure (brBase rt + brHdrIA rt)
  writePackedGenProg ((((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), two_v), zero_v)
  Memory.write addrNA one_v
  Memory.write addrIA zero_v


private theorem realizes_bufClearRootRt :
    Realizes .exact bufClearRootRtProg
      (WordEncoding.encode (α := BufRt))
      (WordEncoding.encode (α := Unit))
      (fun w rt _ => BufRtEnvGen w rt)
      (fun _ _ => 0) := by
  unfold bufClearRootRtProg
  have hwp := realizes_writePackedGen
  realize
  all_goals
    obtain ⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    have hmt2 : 2 ≤ maxTrieNodesWhp c n_max := by unfold maxTrieNodesWhp; omega
    obtain ⟨hna32, hia32, _⟩ := rt_disj_le c U V w n_max base ep hep
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr hna32
    | exact henv.fits_hdr_addr hia32
    | exact rt_meta_safe henv hep (by omega)

/-- Precondition for `bufClearOneRtProg`. -/
def BufClearOnePre (w : ℕ) (p : BufRt × Unit) (s : Memory.State) : Prop :=
  ∃ c U V w₀ n_max base ep tr,
    WhpLargeEnv c U V w₀ n_max w base ∧ (ep = 0 ∨ ep = 1) ∧
    p.1 = mkBufRt c U V w₀ n_max base ep ∧
    BufTrieMemRep base c U V w₀ n_max ep tr s.mem ∧
    ClearableBufTrie tr

/-- One elementary cleanup step `bufClearOne`. -/
def bufClearOneRtProg (p : BufRt × Unit) : Memory.Prog Unit := do
  let rt := p.1
  let addrNA ← pure (brBase rt + brHdrNA rt)
  let na ← Memory.read addrNA
  let one_v ← pure 1
  if one_v < na then
    let u ← pure (na - 1)
    bufClearPopRtProg (rt, u)
  else
    bufClearRootRtProg rt

private theorem memoryCost_bufClearOneRtProg_pos (p : BufRt × Unit) (s : Memory.State) :
    1 ≤ memoryCost (bufClearOneRtProg p) s := by
  unfold bufClearOneRtProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  rw [memoryCost_bind, memoryCost_memRead_and_write.1]
  omega

private theorem realizes_bufClearOneRt :
    Realizes .exact bufClearOneRtProg
      (WordEncoding.encode (α := BufRt × Unit))
      (WordEncoding.encode (α := Unit))
      BufClearOnePre
      (fun _ _ => 0) := by
  unfold bufClearOneRtProg
  have hcp := realizes_bufClearPopRt
  have hcr := realizes_bufClearRootRt
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  have hcr_r : ∀ a s', (Memory.spec 0).clientResult s' (Memory.read a) = s'.mem a := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨rt, ⟨⟩⟩
    obtain ⟨c, U, V, w₀, n_max, base, ep, tr, henv, hep, rfl, hrep, hclr⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    have hna32 : brHdrNA (mkBufRt c U V w n_max base ep) < 32 :=
      (rt_disj_le c U V w n_max base ep hep).hdrNA_lt
    have hmem_na : s.mem (base + brHdrNA (mkBufRt c U V w n_max base ep)) = tr.nodeAlloc := by
      have hn := hrep.2.2.1; rcases hep with rfl | rfl <;> exact hn
    simp only [hcs_r, hcr_r] at *
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr hna32
    | exact ⟨c, U, V, w, n_max, base, ep, henv, hep, rfl⟩
    | (dsimp only [mkBufRt, brBase, brHdrNA] at hmem_na
       simp only [mkBufRt, brBase, brHdrNA, brMaxNodes, brOffMeta, brGBits, brW, hmem_na] at *
       have hmt_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.1
       have hna_max := hrep.1
       have hgt : 1 < tr.nodeAlloc := by omega
       set u := tr.nodeAlloc - 1
       have hu1 : 1 ≤ u := by omega
       have hu_lt : u < tr.nodeAlloc := by omega
       have hpar_u : tr.nodeParent u < u := hclr.bounds.2 u hu1 hu_lt
       have hrep_par : readPacked (base + if ep = 0 then offTrieMeta0 c U V w n_max
           else offTrieMeta1 c U V w n_max) (globalPtrBits n_max) w s.mem (4 * u) =
           tr.nodeParent u := (hrep.2.2.2.2.2.1 u hu1 hu_lt).1
       try rw [hrep_par]
       omega)

private theorem bufClearOneRtProg_spec {c U V w n_max base ep : ℕ}
    {tr : BufTrie} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hrep : BufTrieMemRep base c U V w n_max ep tr s.mem)
    (hclr : ClearableBufTrie tr) :
    let rt := mkBufRt c U V w n_max base ep
    let prog := bufClearOneRtProg (rt, ())
    let s' := (Memory.spec 0).clientState s prog
    let tr' := bufClearOne tr
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 15 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BufTrieMemRep base c U V w n_max ep tr' s'.mem ∧
    BufEpFrame base c U V w n_max ep s.mem s'.mem := by
  have hth := henv.2.2.2.1
  have hw := henv.2.1
  have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  set rt := mkBufRt c U V w n_max base ep
  have hd : BufRtDisj c w n_max rt := rt_disj_le c U V w n_max base ep hep
  obtain ⟨hna_lt_sp, hia_lt_sp, -, hm_seg, -⟩ : BufRtSegLe c U V w n_max base rt :=
      rt_seg_le c U V w n_max base ep hep
  have hmt_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.1
  have h0_g : 0 < 2 ^ globalPtrBits n_max := Nat.two_pow_pos _
  have h0_fit : Fits w 0 := Nat.two_pow_pos w
  obtain ⟨hna, -, hhna, -, -, hpar, hlf, -⟩ := bufTrieMemRep_iff_rt.mp hrep
  have hT := BufTables.of_rep hrep
  dsimp only [bufClearOne]
  unfold bufClearOneRtProg bufClearPopRtProg bufClearPopTailRtProg bufClearRootRtProg
  simp only [pure_bind]
  by_cases hgt : 1 < tr.nodeAlloc
  · -- Pop the last node `u := nodeAlloc - 1`: clear its parent edge and its leaf slot.
    rw [ite_eq_left hgt]
    set u := tr.nodeAlloc - 1
    have hu_fit : Fits w u := henv.fits_of_le_n_max (by omega)
    have hpar_u : tr.nodeParent u < u := hclr.bounds.2 u (by omega) (by omega)
    have hiP : 4 * u < 6 * maxTrieNodesWhp c n_max := by omega
    have hiC : 4 * u + 1 < 6 * maxTrieNodesWhp c n_max := by omega
    have hi2 : 4 * u + 2 < 6 * maxTrieNodesWhp c n_max := by omega
    have hpc := hpar u (by omega) (by omega)
    obtain ⟨me, hedge, hedge_fr, hedge_T⟩ := bufClearEdgeRtProg_step (ch := tr.nodeChar u) henv hep
      hT (show tr.nodeParent u < maxTrieNodesWhp c n_max by omega)
    refine CostBoundedStep.runSpec ((CostBoundedStep.memRead hna_lt_sp hhna).bind
      (.if_pos hgt ((CostBoundedStep.readPackedGen hw hiP hm_seg hpc.1).bind
      ((CostBoundedStep.readPackedGen hw hiC hm_seg hpc.2).bind
      (hedge.bind ((CostBoundedStep.writePackedGen hw hgk hi2 hm_seg).bind
      ((CostBoundedStep.memWrite hna_lt_sp hu_fit).bind
        (CostBoundedStep.memWrite hia_lt_sp h0_fit)))))))) le_rfl ?_
      (((hedge_fr.trans (bufEpFrame_writeMeta hw hep hi2)).trans
        (bufEpFrame_write_hdrNA hw hep)).trans (bufEpFrame_write_hdrIA hw hep))
    refine BufTables.bufTrieMemRep (((hedge_T.writeMeta hd hw hi2 h0_g).writeHdrNA hd hw
      u).writeHdrIA hd hw 0) (show u ≤ _ by omega) (Nat.zero_le _) (fun _ _ _ _ => rfl)
      (fun v hv1 hv => ?_) (fun v hv => ?_) (fun j hj => absurd hj (Nat.not_lt_zero _))
    · have := hpar v hv1 (by dsimp only at hv; omega)
      simp only [Function.update_apply] at hv ⊢
      split_ifs <;> omega
    · have := hlf v (by dsimp only at hv; omega)
      simp only [Function.update_apply] at hv ⊢
      split_ifs <;> omega
  · -- Reset to the root alone.
    rw [ite_eq_right hgt]
    have hi2 : 2 < 6 * maxTrieNodesWhp c n_max := by unfold maxTrieNodesWhp; omega
    refine CostBoundedStep.runSpec ((CostBoundedStep.memRead hna_lt_sp hhna).bind
      (.if_neg hgt ((CostBoundedStep.writePackedGen hw hgk hi2 hm_seg).bind
      ((CostBoundedStep.memWrite hna_lt_sp (henv.fits_const (by decide))).bind
        (CostBoundedStep.memWrite hia_lt_sp h0_fit))))) (by norm_num) ?_
      (((bufEpFrame_writeMeta hw hep hi2).trans (bufEpFrame_write_hdrNA hw hep)).trans
        (bufEpFrame_write_hdrIA hw hep))
    refine BufTables.bufTrieMemRep (((hT.writeMeta hd hw hi2 h0_g).writeHdrNA hd hw 1).writeHdrIA
      hd hw 0) (show 1 ≤ _ by unfold maxTrieNodesWhp; omega) (Nat.zero_le _) (fun _ _ _ _ => rfl)
      (fun v hv1 hv => ?_) (fun v hv => ?_) (fun j hj => absurd hj (Nat.not_lt_zero _))
    · dsimp only at hv
      omega
    · simp only [Function.update_apply] at hv ⊢
      split_ifs <;> omega

/-- Parameter-free wrapper for `iterate bufClearOneRtProg`. -/
def bufClearLoopGenProg : (BufRt × Unit) × ℕ → Memory.Prog Unit
  | ((rt, x), k) => iterate bufClearOneRtProg rt k x

theorem realizes_bufClearLoopGen :
    Realizes .exact bufClearLoopGenProg
      (WordEncoding.encode (α := (BufRt × Unit) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((rt, x), k) s => iterationSafe bufClearOneRtProg BufClearOnePre w rt k x s)
      (fun _ _ => 0) :=
  Realizes.iterate₀
    (WordEncoding.encode (α := BufRt))
    (WordEncoding.encode (α := Unit))
    realizes_bufClearOneRt
    memoryCost_bufClearOneRtProg_pos

theorem bufClearLoop_spec {c U V w n_max base ep : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1) :
    let rt := mkBufRt c U V w n_max base ep
    ∀ k (tr : BufTrie) (s : Memory.State),
      BufTrieMemRep base c U V w n_max ep tr s.mem →
      ClearableBufTrie tr →
      let prog := bufClearLoopGenProg ((rt, ()), k)
      let s' := (Memory.spec 0).clientState s prog
      let tr' := bufClearSteps k tr
      iterationSafe bufClearOneRtProg BufClearOnePre w rt k () s ∧
      s'.frontier = s.frontier ∧
      memoryCost prog s ≤ 15 * k ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      BufTrieMemRep base c U V w n_max ep tr' s'.mem ∧
      BufEpFrame base c U V w n_max ep s.mem s'.mem := by
  intro rt k tr s hrep hclr
  -- `J r () t`: `r` steps remain from `t`, which represents a clearable trie `tr'` reaching the
  -- target.
  let J : ℕ → Unit → Memory.State → Prop := fun r _ t => ∃ tr',
    bufClearSteps r tr' = bufClearSteps k tr ∧ ClearableBufTrie tr' ∧
    BufTrieMemRep base c U V w n_max ep tr' t.mem ∧ t.frontier = s.frontier ∧
    BufEpFrame base c U V w n_max ep s.mem t.mem
  have hJ : ∀ r t, J (r + 1) () t →
      BufClearOnePre w (rt, ()) t ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) t (bufClearOneRtProg (rt, ())) ∧
      memoryCost (bufClearOneRtProg (rt, ())) t ≤ 15 ∧
      J r () ((Memory.spec 0).clientState t (bufClearOneRtProg (rt, ()))) := by
    rintro r t ⟨tr', heq, hclr', hrep', hfr, hbfr⟩
    obtain ⟨hfr1, hmc1, hvp1, hrep1, hbfr1⟩ := bufClearOneRtProg_spec henv hep hrep' hclr' (s := t)
    exact ⟨⟨c, U, V, w, n_max, base, ep, tr', henv, hep, rfl, hrep', hclr'⟩, hvp1, hmc1,
      bufClearOne tr', heq, hclr'.clearOne_step.1, hrep1, hfr1.trans hfr, hbfr.trans hbfr1⟩
  have hJk : J k () s := ⟨tr, rfl, hclr, hrep, rfl, BufEpFrame.refl _⟩
  obtain ⟨hsafe, hvp, tr', htr', -, hrep', hfr', hbfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := bufClearOneRtProg)
    (safe := BufClearOnePre) (d := rt) (n := k) (fun j => J (k - j))
    (fun j hj _ t h => by
      obtain ⟨hpre, hvp1, -, hJ'⟩ :=
        hJ (k - (j + 1)) t (by rwa [show k - (j + 1) + 1 = k - j by omega])
      exact ⟨hpre, hvp1, hJ'⟩)
    (a := ()) (s := s) (by rwa [Nat.sub_zero])
  have hmc := memoryCost_iterate_le_potential bufClearOneRtProg rt J (fun _ _ => 0) _
    (fun j _ t h => ⟨(hJ j t h).2.2.2, Nat.add_le_add_right (hJ j t h).2.2.1 0⟩) k () s hJk
  obtain rfl : tr' = bufClearSteps k tr := by rwa [Nat.sub_self] at htr'
  exact ⟨hsafe, hfr', hmc, hvp, hrep', hbfr'⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
