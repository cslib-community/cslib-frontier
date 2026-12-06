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
# Internal Deamortized Trie Clear Loop (`bufClearLoopGenProg`)

Internal `ClearableBufTrie` iterative edge-popping and node-clearing loop consumed privately by
`Clear`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufClearLoopGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufClearLoopGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufClearLoop_spec`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- Clear `trieChild par ch := 0` when `ch < powBChar` (`d = (rt, (par, ch))`,
`par < maxNodes`). -/
@[irreducible] private def bufClearEdgeRtProg (d : BufRt × (ℕ × ℕ)) : Memory.Prog Unit := do
  let rt := d.1
  if d.2.2 < rt.powBChar then
    let idxC ← pure (d.2.1 * rt.powBChar + d.2.2)
    let zero_v ← pure 0
    writePackedGenProg ((((rt.base, rt.offChild), (rt.gBits, rt.w)), idxC), zero_v)
  else
    pure ()

private theorem realizesBounded_bufClearEdgeRt :
    RealizesBounded .exact bufClearEdgeRtProg
      (WordEncoding.encode (α := BufRt × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => d.1.Valid w ∧ d.2.1 < d.1.maxNodes)
      (fun _ _ => 0) := by
  unfold bufClearEdgeRtProg
  have hwp := realizesBounded_writePackedGen
  realize
  all_goals
    rcases d with ⟨rt, ⟨par, ch⟩⟩
    obtain ⟨hv, hpar⟩ := h
    obtain ⟨hfit, hsafe⟩ :=
      rt_child_slot_safe hv (mul_add_lt_mul_bound hpar (by omega : ch < rt.powBChar))
    dsimp only at *
    first
    | exact hfit
    | exact hsafe

private theorem rwConfined_bufClearEdgeRt {w par ch : ℕ} {rt : BufRt} {s : Memory.State}
    (hv : rt.Valid w) (hpar : par < rt.maxNodes) :
    Memory.RWConfined rt.childSet rt.childSet s (bufClearEdgeRtProg (rt, (par, ch))) := by
  unfold bufClearEdgeRtProg
  simp only [pure_bind]
  refine Memory.RWConfined.ite (fun hch => ?_) (fun _ => Memory.RWConfined.pure _)
  exact rwConfined_writePackedGen hv.hw_pos (mul_add_lt_mul_bound hpar hch)
    Set.Subset.rfl Set.Subset.rfl

private theorem bufClearEdgeRtProg_step {w par ch na ia : ℕ} {rt : BufRt}
    {cht : ℕ → ℕ → ℕ} {mdt itt : ℕ → ℕ} {s : Memory.State}
    (hv : rt.Valid w) (hT : BufTables rt na ia cht mdt itt s.mem) (hpar : par < rt.maxNodes) :
    ∃ mem', CostBoundedStep w rt.endAddr s (bufClearEdgeRtProg (rt, (par, ch)))
        { mem := mem', frontier := s.frontier } () 4 ∧
      BufTables rt na ia (Function.update cht par (Function.update (cht par) ch 0))
        mdt itt mem' := by
  obtain rfl := hv.hwEq
  have hw := hv.hw_pos
  have hc_seg := hv.child_seg_le_end
  unfold bufClearEdgeRtProg
  simp only [pure_bind]
  by_cases hch : ch < rt.powBChar
  · have hidx := mul_add_lt_mul_bound hpar hch
    exact ⟨_, .if_pos hch (CostBoundedStep.writePackedGen hw hv.hgBits hidx hc_seg),
      hT.writeChild hv hpar hch (Nat.two_pow_pos _)⟩
  · refine ⟨s.mem, .if_neg hch (.mono (.pure s ())), { hT with child_eq := fun u hu c' hc' => ?_ }⟩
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
  let addrNA ← pure (rt.base + rt.hdrNA)
  let addrIA ← pure (rt.base + rt.hdrIA)
  writePackedGenProg ((((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxLI), zero_v)
  Memory.write addrNA d.2
  Memory.write addrIA zero_v

private theorem realizesBounded_bufClearPopTailRt :
    RealizesBounded .exact bufClearPopTailRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => d.1.Valid w ∧ d.2 < d.1.maxNodes)
      (fun _ _ => 0) := by
  unfold bufClearPopTailRtProg
  have hwp := realizesBounded_writePackedGen
  realize
  all_goals
    rcases d with ⟨rt, u⟩
    obtain ⟨hv, hu⟩ := h
    first
    | exact hv.fits_hdrNA
    | exact hv.fits_hdrIA
    | exact (rt_meta_slot_safe hv (by omega)).1
    | exact (rt_meta_slot_safe hv (by omega)).2

/-- Pop branch of `bufClearOne` (`1 < na`, `u = na - 1`). -/
@[irreducible] private def bufClearPopRtProg (d : BufRt × ℕ) : Memory.Prog Unit := do
  let rt := d.1
  let u ← pure d.2
  let idxP ← pure (4 * u)
  let idxC ← pure (4 * u + 1)
  let par ← readPackedGenProg (((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxP)
  let ch ← readPackedGenProg (((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxC)
  bufClearEdgeRtProg (rt, (par, ch))
  bufClearPopTailRtProg (rt, u)

private theorem realizesBounded_bufClearPopRt :
    RealizesBounded .exact bufClearPopRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s => d.1.Valid w ∧ d.2 < d.1.maxNodes ∧ d.1.rdMeta s.mem (4 * d.2) < d.1.maxNodes)
      (fun _ _ => 0) := by
  unfold bufClearPopRtProg
  have hrp := realizesBounded_readPackedGen
  have hce := realizesBounded_bufClearEdgeRt
  have hpt := realizesBounded_bufClearPopTailRt
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨rt, u⟩
    simp only [hcs] at *
    first
    | exact (rt_meta_slot_safe h.1 (by omega)).1
    | exact (rt_meta_slot_safe h.1 (by omega)).2
    | exact h.1
    | exact h.2.1
    | exact h.2.2

/-- Root branch of `bufClearOne` (`na ≤ 1`): clear `nodeLeafItem 0 := 0` and set
`(hdrNA, hdrIA) := (1, 0)`. -/
@[irreducible] private def bufClearRootRtProg (rt : BufRt) : Memory.Prog Unit := do
  let two_v ← pure 2
  let one_v ← pure 1
  let zero_v ← pure 0
  let addrNA ← pure (rt.base + rt.hdrNA)
  let addrIA ← pure (rt.base + rt.hdrIA)
  writePackedGenProg ((((rt.base, rt.offMeta), (rt.gBits, rt.w)), two_v), zero_v)
  Memory.write addrNA one_v
  Memory.write addrIA zero_v

private theorem realizesBounded_bufClearRootRt :
    RealizesBounded .exact bufClearRootRtProg
      (WordEncoding.encode (α := BufRt))
      (WordEncoding.encode (α := Unit))
      (fun w rt _ => rt.Valid w)
      (fun _ _ => 0) := by
  unfold bufClearRootRtProg
  have hwp := realizesBounded_writePackedGen
  realize
  all_goals
    have hmn := h.hmaxNodesPos
    first
    | exact h.fits_hdrNA
    | exact h.fits_hdrIA
    | exact (rt_meta_slot_safe h (by omega)).2
    | exact h.fits_const (by omega)

/-- Precondition for `bufClearOneRtProg`. -/
def BufClearOnePre (w : ℕ) (p : BufRt × Unit) (s : Memory.State) : Prop :=
  p.1.Valid w ∧ ∃ tr, p.1.MemRep tr s.mem ∧ ClearableBufTrie tr

/-- One elementary cleanup step `bufClearOne`. -/
def bufClearOneRtProg (p : BufRt × Unit) : Memory.Prog Unit := do
  let rt := p.1
  let addrNA ← pure (rt.base + rt.hdrNA)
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

private theorem realizesBounded_bufClearOneRt :
    RealizesBounded .exact bufClearOneRtProg
      (WordEncoding.encode (α := BufRt × Unit))
      (WordEncoding.encode (α := Unit))
      BufClearOnePre
      (fun _ _ => 0) := by
  unfold bufClearOneRtProg
  have hcp := realizesBounded_bufClearPopRt
  have hcr := realizesBounded_bufClearRootRt
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  have hcr_r : ∀ a s', (Memory.spec 0).clientResult s' (Memory.read a) = s'.mem a := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨rt, ⟨⟩⟩
    obtain ⟨hv, tr, hrep, hclr⟩ := h
    have hmem_na : s.mem (rt.base + rt.hdrNA) = tr.nodeAlloc := hrep.2.2.1
    simp only [hcs_r, hcr_r, hmem_na] at *
    first
    | exact hv.fits_hdrNA
    | exact hv.fits_const (by decide)
    | exact hv
    | exact hclr.bounds.1
    | (have hna_max := hrep.1
       have hgt : 1 < tr.nodeAlloc := by omega
       set u := tr.nodeAlloc - 1
       have hpar_u : tr.nodeParent u < u := hclr.bounds.2 u (by omega) (by omega)
       have hrep_par : rt.rdMeta s.mem (4 * u) = tr.nodeParent u :=
         (hrep.2.2.2.2.2.1 u (by omega) (by omega)).1
       omega)

private theorem rwConfined_bufClearOneRt {w : ℕ} {rt : BufRt} {tr : BufTrie} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem) (hclr : ClearableBufTrie tr) :
    Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s (bufClearOneRtProg (rt, ())) := by
  have hw := hv.hw_pos
  have hna := hrep.1
  have haNA : rt.base + rt.hdrNA ∈ rt.hdrSet ∪ rt.childSet ∪ rt.metaSet :=
    Or.inl (Or.inl (Or.inl rfl))
  have haIA : rt.base + rt.hdrIA ∈ rt.hdrSet ∪ rt.childSet ∪ rt.metaSet :=
    Or.inl (Or.inl (Or.inr rfl))
  have hmR : rt.metaSet ⊆ rt.hdrSet ∪ rt.childSet ∪ rt.metaSet := fun _ ha => Or.inr ha
  unfold bufClearOneRtProg bufClearPopRtProg bufClearPopTailRtProg bufClearRootRtProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  refine Memory.RWConfined.read_bind haNA (Memory.RWConfined.ite (fun hgt => ?_) (fun _ => ?_))
  · rw [hrep.2.2.1] at hgt ⊢
    set u := tr.nodeAlloc - 1
    have hpar_lt : rt.rdMeta s.mem (4 * u) < rt.maxNodes := by
      rw [(hrep.2.2.2.2.2.1 u (by omega) (by omega)).1]
      exact (hclr.bounds.2 u (by omega) (by omega)).trans_le (by omega)
    refine rwConfined_readPackedGen_bind hw (show 4 * u < 6 * rt.maxNodes by omega) hmR ?_
    refine rwConfined_readPackedGen_bind hw (show 4 * u + 1 < 6 * rt.maxNodes by omega) hmR ?_
    refine Memory.RWConfined.bind_same
      ((rwConfined_bufClearEdgeRt hv hpar_lt).mono
        (fun _ ha => Or.inl (Or.inr ha)) (fun _ ha => Or.inl (Or.inr ha))) ?_
    refine Memory.RWConfined.bind_same
      (rwConfined_writePackedGen hw (show 4 * u + 2 < 6 * rt.maxNodes by omega) hmR hmR) ?_
    exact Memory.RWConfined.write_bind haNA (Memory.RWConfined.write haIA)
  · have hmn := hv.hmaxNodesPos
    refine Memory.RWConfined.bind_same
      (rwConfined_writePackedGen hw (show 2 < 6 * rt.maxNodes by omega) hmR hmR) ?_
    exact Memory.RWConfined.write_bind haNA (Memory.RWConfined.write haIA)

private theorem bufClearOneRt_pop {rt : BufRt} {tr : BufTrie} {s : Memory.State}
    (hv : rt.Valid rt.w) (hrep : rt.MemRep tr s.mem) (hclr : ClearableBufTrie tr)
    (hgt : 1 < tr.nodeAlloc)
    (hrw : Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s (bufClearOneRtProg (rt, ()))) :
    let prog := bufClearOneRtProg (rt, ())
    let s' := (Memory.spec 0).clientState s prog
    let tr' := bufClearOne tr
    s'.frontier = s.frontier ∧ memoryCost prog s ≤ 15 ∧
    ValidProg rt.w rt.endAddr s prog ∧ rt.MemRep tr' s'.mem ∧
    Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s prog := by
  have hw := hv.hw_pos
  have hgk := hv.hgBits
  have hm_seg := hv.meta_seg_le_end
  have h0_g : 0 < 2 ^ rt.gBits := Nat.two_pow_pos _
  have h0_fit : Fits rt.w 0 := Nat.two_pow_pos rt.w
  have hrep' := hrep
  obtain ⟨hna, -, hhna, -, -, hpar, hlf, -⟩ := hrep'
  have hT := BufTables.of_rep hrep
  dsimp only [bufClearOne]
  rw [ite_eq_left hgt]
  set u := tr.nodeAlloc - 1
  have hu_fit : Fits rt.w u := hv.fits_four_maxNodes.of_le (by omega)
  have hpar_u : tr.nodeParent u < u := hclr.bounds.2 u (by omega) (by omega)
  have hpc := hpar u (by omega) (by omega)
  have hm0 : 4 * u < 6 * rt.maxNodes := by omega
  have hm1 : 4 * u + 1 < 6 * rt.maxNodes := by omega
  have hm2 : 4 * u + 2 < 6 * rt.maxNodes := by omega
  obtain ⟨me, hedge, hedge_T⟩ := bufClearEdgeRtProg_step (ch := tr.nodeChar u) hv hT
    (show tr.nodeParent u < rt.maxNodes by omega)
  have hna_r := CostBoundedStep.memRead (w := rt.w) (F := rt.endAddr) hv.hdrNA_lt_end hhna
  have hstep : CostBoundedStep rt.w rt.endAddr s (bufClearOneRtProg (rt, ()))
      { mem := Function.update (Function.update
            (writePacked (rt.base + rt.offMeta) rt.gBits rt.w me (4 * u + 2) 0)
            (rt.base + rt.hdrNA) u) (rt.base + rt.hdrIA) 0,
        frontier := s.frontier } () 15 := by
    unfold bufClearOneRtProg bufClearPopRtProg bufClearPopTailRtProg
    simp only [pure_bind]
    refine (hna_r.bind (.if_pos hgt ((CostBoundedStep.readPackedGen hw hm0 hm_seg hpc.1).bind
      ((CostBoundedStep.readPackedGen hw hm1 hm_seg hpc.2).bind
      (hedge.bind ((CostBoundedStep.writePackedGen hw hgk hm2 hm_seg).bind
      ((CostBoundedStep.memWrite hv.hdrNA_lt_end hu_fit).bind
        (CostBoundedStep.memWrite hv.hdrIA_lt_end h0_fit)))))))).mono (C' := 15) ?_
    omega
  refine ⟨hstep.clientState_eq ▸ rfl, hstep.memoryCost_le, hstep.validProg, ?_, hrw⟩
  rw [hstep.clientState_eq]
  refine (((hedge_T.writeMeta hv hm2 h0_g).writeHdrNA hv u).writeHdrIA hv 0).memRep
    (tr := { tr with
      nodeAlloc := u
      itemAlloc := 0
      trieChild := Function.update tr.trieChild (tr.nodeParent u)
        (Function.update (tr.trieChild (tr.nodeParent u)) (tr.nodeChar u) 0)
      nodeLeafItem := Function.update tr.nodeLeafItem u 0 })
    (by
      dsimp only
      omega)
    (Nat.zero_le _) (fun _ _ _ _ => rfl) (fun v hv1 hv' => ?_)
    (fun v hv' => ?_) (fun j hj => absurd hj (Nat.not_lt_zero _))
  · have := hpar v hv1 (by
      dsimp only at hv'
      omega)
    simp only [Function.update_apply] at hv' ⊢
    split_ifs <;> omega
  · have := hlf v (by
      dsimp only at hv'
      omega)
    simp only [Function.update_apply] at hv' ⊢
    split_ifs <;> omega

private theorem bufClearOneRt_root {rt : BufRt} {tr : BufTrie} {s : Memory.State}
    (hv : rt.Valid rt.w) (hrep : rt.MemRep tr s.mem) (hgt : ¬ 1 < tr.nodeAlloc)
    (hrw : Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s (bufClearOneRtProg (rt, ()))) :
    let prog := bufClearOneRtProg (rt, ())
    let s' := (Memory.spec 0).clientState s prog
    let tr' := bufClearOne tr
    s'.frontier = s.frontier ∧ memoryCost prog s ≤ 15 ∧
    ValidProg rt.w rt.endAddr s prog ∧ rt.MemRep tr' s'.mem ∧
    Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s prog := by
  have hw := hv.hw_pos
  have hgk := hv.hgBits
  have hm_seg := hv.meta_seg_le_end
  have h0_g : 0 < 2 ^ rt.gBits := Nat.two_pow_pos _
  have h0_fit : Fits rt.w 0 := Nat.two_pow_pos rt.w
  have hrep' := hrep
  obtain ⟨-, -, hhna, -, -, -, hlf, -⟩ := hrep'
  have hT := BufTables.of_rep hrep
  dsimp only [bufClearOne]
  rw [ite_eq_right hgt]
  have hmn := hv.hmaxNodesPos
  have hm2_0 : 2 < 6 * rt.maxNodes := by omega
  have h1_fit : Fits rt.w 1 := hv.fits_four_maxNodes.of_le (by omega)
  have hna_r := CostBoundedStep.memRead (w := rt.w) (F := rt.endAddr) hv.hdrNA_lt_end hhna
  have hstep : CostBoundedStep rt.w rt.endAddr s (bufClearOneRtProg (rt, ()))
      { mem := Function.update (Function.update
            (writePacked (rt.base + rt.offMeta) rt.gBits rt.w s.mem 2 0)
            (rt.base + rt.hdrNA) 1) (rt.base + rt.hdrIA) 0,
        frontier := s.frontier } () 15 := by
    unfold bufClearOneRtProg bufClearRootRtProg
    simp only [pure_bind]
    refine (hna_r.bind (.if_neg hgt ((CostBoundedStep.writePackedGen hw hgk hm2_0 hm_seg).bind
      ((CostBoundedStep.memWrite hv.hdrNA_lt_end h1_fit).bind
        (CostBoundedStep.memWrite hv.hdrIA_lt_end h0_fit))))).mono (C' := 15) (by omega)
  refine ⟨hstep.clientState_eq ▸ rfl, hstep.memoryCost_le, hstep.validProg, ?_, hrw⟩
  rw [hstep.clientState_eq]
  refine (((hT.writeMeta hv hm2_0 h0_g).writeHdrNA hv 1).writeHdrIA
    hv 0).memRep hv.hmaxNodesPos (Nat.zero_le _) (fun _ _ _ _ => rfl)
    (fun v hv1 hv' => by
      dsimp only at hv'
      omega) (fun v hv' => ?_) (fun j hj => absurd hj (Nat.not_lt_zero _))
  simp only [Function.update_apply] at hv' ⊢
  split_ifs <;> omega

private theorem bufClearOneRtProg_spec {w : ℕ} {rt : BufRt} {tr : BufTrie} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem) (hclr : ClearableBufTrie tr) :
    let prog := bufClearOneRtProg (rt, ())
    let s' := (Memory.spec 0).clientState s prog
    let tr' := bufClearOne tr
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 15 ∧
    ValidProg w rt.endAddr s prog ∧
    rt.MemRep tr' s'.mem ∧
    Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s prog := by
  have hrw := rwConfined_bufClearOneRt hv hrep hclr
  obtain rfl := hv.hwEq
  by_cases hgt : 1 < tr.nodeAlloc
  · exact bufClearOneRt_pop hv hrep hclr hgt hrw
  · exact bufClearOneRt_root hv hrep hgt hrw

/-- Parameter-free wrapper for `iterate bufClearOneRtProg`. -/
def bufClearLoopGenProg : (BufRt × Unit) × ℕ → Memory.Prog Unit
  | ((rt, x), k) => iterate bufClearOneRtProg rt k x

theorem realizesBounded_bufClearLoopGen :
    RealizesBounded .exact bufClearLoopGenProg
      (WordEncoding.encode (α := (BufRt × Unit) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((rt, x), k) s => iterationSafe bufClearOneRtProg BufClearOnePre w rt k x s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀
    (WordEncoding.encode (α := BufRt))
    (WordEncoding.encode (α := Unit))
    realizesBounded_bufClearOneRt
    memoryCost_bufClearOneRtProg_pos

theorem bufClearLoop_spec {w : ℕ} {rt : BufRt} (hv : rt.Valid w) :
    ∀ k (tr : BufTrie) (s : Memory.State),
      rt.MemRep tr s.mem →
      ClearableBufTrie tr →
      let prog := bufClearLoopGenProg ((rt, ()), k)
      let s' := (Memory.spec 0).clientState s prog
      let tr' := bufClearSteps k tr
      iterationSafe bufClearOneRtProg BufClearOnePre w rt k () s ∧
      s'.frontier = s.frontier ∧
      memoryCost prog s ≤ 15 * k ∧
      ValidProg w rt.endAddr s prog ∧
      rt.MemRep tr' s'.mem ∧
      Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
        (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s prog := by
  intro k tr s hrep hclr
  let J : ℕ → Unit → Memory.State → Prop := fun r _ t => ∃ tr',
    bufClearSteps r tr' = bufClearSteps k tr ∧ ClearableBufTrie tr' ∧
    rt.MemRep tr' t.mem ∧ t.frontier = s.frontier
  have hJ : ∀ r t, J (r + 1) () t →
      BufClearOnePre w (rt, ()) t ∧
      Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
        (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) t (bufClearOneRtProg (rt, ())) ∧
      ValidProg w rt.endAddr t (bufClearOneRtProg (rt, ())) ∧
      memoryCost (bufClearOneRtProg (rt, ())) t ≤ 15 ∧
      J r () ((Memory.spec 0).clientState t (bufClearOneRtProg (rt, ()))) := by
    rintro r t ⟨tr', heq, hclr', hrep', hfr⟩
    obtain ⟨hfr1, hmc1, hvp1, hrep1, hrw1⟩ := bufClearOneRtProg_spec hv hrep' hclr' (s := t)
    exact ⟨⟨hv, tr', hrep', hclr'⟩, hrw1, hvp1, hmc1, bufClearOne tr', heq, hclr'.clearOne_step.1,
      hrep1, hfr1.trans hfr⟩
  have hrw : Memory.RWConfined (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)
      (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) s (bufClearLoopGenProg ((rt, ()), k)) :=
    Memory.RWConfined.iterate (fun i x t => J (k - i) x t) ⟨tr, rfl, hclr, hrep, rfl⟩
      fun i hi _ t hJi => by
        rw [show k - i = (k - (i + 1)) + 1 by omega] at hJi
        obtain ⟨_, hr, _, _, hnext⟩ := hJ (k - (i + 1)) t hJi
        exact ⟨hr, hnext⟩
  obtain ⟨hsafe, hvp, hmc, tr', htr', -, hrep', hfr'⟩ :=
    validProg_iterate_potential (body := bufClearOneRtProg) (safe := BufClearOnePre)
      (B := 15) J (fun _ _ => 0)
      (fun r () t h => ⟨(hJ r t h).1, (hJ r t h).2.2⟩)
      ⟨tr, rfl, hclr, hrep, rfl⟩
  obtain rfl : tr' = bufClearSteps k tr := htr'
  exact ⟨hsafe, hfr', hmc, hvp, hrep', hrw⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
