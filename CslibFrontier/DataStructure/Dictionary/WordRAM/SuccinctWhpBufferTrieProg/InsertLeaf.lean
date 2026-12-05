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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
import CslibFrontier.Tactic.Realize

/-!
# Internal Leaf Commit Helpers (`bufInsertLeafRtProg`)

Internal leaf-item allocation and active-item update subroutine consumed privately by `Insert`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufInsertLeafRtProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufInsertLeafPre`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_bufInsertLeafRt`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufInsertLeafRtProg_spec`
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

/-- Write `(itemLeaf id, itemBucket id, itemLoc id) := (leaf, b, loc)` for `id < qEp`
(`d = (((rt, id), leaf), (b, loc))`). -/
@[irreducible] private def bufWriteItemTripleRtProg
    (d : ((BufRt × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let rt := d.1.1.1
  let id ← pure d.1.1.2
  let idxB ← pure (brQEp rt + id)
  let idxL ← pure (2 * brQEp rt + id)
  writePackedGenProg ((((brBase rt, brOffItems rt), (brGBits rt, brW rt)), id), d.1.2)
  writePackedGenProg ((((brBase rt, brOffItems rt), (brGBits rt, brW rt)), idxB), d.2.1)
  writePackedGenProg ((((brBase rt, brOffItems rt), (brGBits rt, brW rt)), idxL), d.2.2)

private theorem realizes_bufWriteItemTripleRt :
    Realizes .exact bufWriteItemTripleRtProg
      (WordEncoding.encode (α := ((BufRt × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => BufRtEnvGen w d.1.1.1 ∧ d.1.1.2 < brQEp d.1.1.1)
      (fun _ _ => 0) := by
  unfold bufWriteItemTripleRtProg
  have hwp := realizes_writePackedGen
  realize
  all_goals
    rcases d with ⟨⟨⟨rt, id⟩, leaf⟩, ⟨b, loc⟩⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hid⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    dsimp only [mkBufRt, brQEp] at hid ⊢
    obtain ⟨_, _, _, _, _, hq6_le⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have h6q : 6 * qEpochWhp n_max + 6 ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans hq6_le
    first
    | exact henv.fits_of_le_n_max (by omega)
    | exact rt_items_safe henv hep (by omega)

/-- `bufWriteItemTripleRtProg` writes `leaf`, `b`, `loc` at item-table entries `id`, `qEp + id` and
`2 * qEp + id`. -/
private theorem bufWriteItemTripleRtProg_step {c U V w n_max base ep id leaf b loc : ℕ}
    {s : Memory.State} (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hid : id < qEpochWhp n_max) :
    CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (bufWriteItemTripleRtProg (((mkBufRt c U V w n_max base ep, id), leaf), (b, loc)))
      { mem := writePacked (base + brOffItems (mkBufRt c U V w n_max base ep))
          (globalPtrBits n_max) w
          (writePacked (base + brOffItems (mkBufRt c U V w n_max base ep)) (globalPtrBits n_max) w
            (writePacked (base + brOffItems (mkBufRt c U V w n_max base ep)) (globalPtrBits n_max)
              w s.mem id leaf) (qEpochWhp n_max + id) b) (2 * qEpochWhp n_max + id) loc,
        frontier := s.frontier } () 12 := by
  have hgk := globalPtrBits_le_of_lt_pow henv.2.2.2.2.1 henv.2.2.2.2.2.1
  have hi_seg := (rt_seg_le c U V w n_max base ep hep).items_le
  have hi0 : id < 6 * qEpochWhp n_max + 6 := by omega
  have hi1 : qEpochWhp n_max + id < 6 * qEpochWhp n_max + 6 := by omega
  have hi2 : 2 * qEpochWhp n_max + id < 6 * qEpochWhp n_max + 6 := by omega
  unfold bufWriteItemTripleRtProg
  simp only [pure_bind]
  exact .mono ((CostBoundedStep.writePackedGen henv.2.1 hgk hi0 hi_seg).bind
    ((CostBoundedStep.writePackedGen henv.2.1 hgk hi1 hi_seg).bind
      (CostBoundedStep.writePackedGen henv.2.1 hgk hi2 hi_seg)))

/-- Fresh-slot branch of `bufInsert` (`id1 = 0`, `d = ((rt, leaf), (b, loc))`). -/
@[irreducible] private def bufInsertFreshRtProg
    (d : (BufRt × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let rt := d.1.1
  let leaf ← pure d.1.2
  let addrIA ← pure (brBase rt + brHdrIA rt)
  let id ← Memory.read addrIA
  let id1 ← pure (id + 1)
  Memory.write addrIA id1
  let idxLI ← pure (4 * leaf + 2)
  let idxAct ← pure (4 * leaf + 3)
  let one_v ← pure 1
  writePackedGenProg ((((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxLI), id1)
  writePackedGenProg ((((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxAct), one_v)
  bufWriteItemTripleRtProg (((rt, id), leaf), d.2)

private theorem realizes_bufInsertFreshRt :
    Realizes .exact bufInsertFreshRtProg
      (WordEncoding.encode (α := (BufRt × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d s => BufRtEnvGen w d.1.1 ∧ d.1.2 < brMaxNodes d.1.1 ∧
        s.mem (brBase d.1.1 + brHdrIA d.1.1) < brQEp d.1.1)
      (fun _ _ => 0) := by
  unfold bufInsertFreshRtProg
  have hwp := realizes_writePackedGen
  have hwt := realizes_bufWriteItemTripleRt
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  have hcr_r : ∀ a s', (Memory.spec 0).clientResult s' (Memory.read a) = s'.mem a := fun _ _ => rfl
  have hcs_w : ∀ a v s', (Memory.spec 0).clientState s' (Memory.write a v) =
      { mem := Function.update s'.mem a v, frontier := s'.frontier } := fun _ _ _ => rfl
  have hcs_wp : ∀ x s', (Memory.spec 0).clientState s' (writePackedGenProg x) =
      { mem := writePacked (x.1.1.1.1 + x.1.1.1.2) x.1.1.2.1 x.1.1.2.2 s'.mem x.1.2 x.2,
        frontier := s'.frontier } := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨⟨rt, leaf⟩, ⟨b, loc⟩⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hleaf, hid_lt⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    dsimp only [mkBufRt, brMaxNodes, brQEp, brBase, brHdrIA] at hleaf hid_lt ⊢
    have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, htm_le, _⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have h6mt : 6 * maxTrieNodesWhp c n_max ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans htm_le
    have hia32 : brHdrIA (mkBufRt c U V w n_max base ep) < 32 :=
      (rt_disj_le c U V w n_max base ep hep).hdrIA_lt
    simp only [hcs_r, hcr_r, hcs_w, hcs_wp] at *
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr hia32
    | exact henv.fits_of_le_n_max (by dsimp [mkBufRt, brBase, brHdrIA] at *; omega)
    | exact rt_meta_safe henv hep (by omega)
    | exact ⟨c, U, V, w, n_max, base, ep, henv, hep, rfl⟩
    | (dsimp only [mkBufRt, brBase, brHdrIA, brQEp] at *; omega)

/-- Existing-slot branch of `bufInsert` (`id1 ≠ 0`, `id = id1 - 1 < qEp`,
`d = (((rt, leaf), id), (b, loc))`). -/
@[irreducible] private def bufInsertUpdRtProg
    (d : ((BufRt × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let rt := d.1.1.1
  let leaf ← pure d.1.1.2
  let id ← pure d.1.2
  let idxAct ← pure (4 * leaf + 3)
  let idxB ← pure (brQEp rt + id)
  let idxL ← pure (2 * brQEp rt + id)
  let one_v ← pure 1
  writePackedGenProg ((((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxAct), one_v)
  writePackedGenProg ((((brBase rt, brOffItems rt), (brGBits rt, brW rt)), idxB), d.2.1)
  writePackedGenProg ((((brBase rt, brOffItems rt), (brGBits rt, brW rt)), idxL), d.2.2)

private theorem realizes_bufInsertUpdRt :
    Realizes .exact bufInsertUpdRtProg
      (WordEncoding.encode (α := ((BufRt × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => BufRtEnvGen w d.1.1.1 ∧ d.1.1.2 < brMaxNodes d.1.1.1 ∧
        d.1.2 < brQEp d.1.1.1)
      (fun _ _ => 0) := by
  unfold bufInsertUpdRtProg
  have hwp := realizes_writePackedGen
  realize
  all_goals
    rcases d with ⟨⟨⟨rt, leaf⟩, id⟩, ⟨b, loc⟩⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hleaf, hid⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    dsimp only [mkBufRt, brMaxNodes, brQEp] at hleaf hid ⊢
    obtain ⟨_, _, _, _, htm_le, hq6_le⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have h6mt : 6 * maxTrieNodesWhp c n_max ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans htm_le
    have h6q : 6 * qEpochWhp n_max + 6 ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans hq6_le
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | exact rt_meta_safe henv hep (by omega)
    | exact rt_items_safe henv hep (by omega)

/-- Leaf completion helper for `bufInsert` (`d = ((rt, leaf), (b, loc))`). -/
@[irreducible] def bufInsertLeafRtProg :
    (BufRt × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((rt, leaf), b_loc) => do
    let idxLI ← pure (4 * leaf + 2)
    let id1 ← readPackedGenProg (((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxLI)
    if id1 = 0 then
      bufInsertFreshRtProg ((rt, leaf), b_loc)
    else
      let id ← pure (id1 - 1)
      bufInsertUpdRtProg (((rt, leaf), id), b_loc)

/-- Precondition for `bufInsertLeafRtProg`. -/
@[expose] def BufInsertLeafPre (w : ℕ) :
    (BufRt × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((rt, leaf), _), s =>
    ∃ c U V w₀ n_max base ep tr,
      WhpLargeEnv c U V w₀ n_max w base ∧ (ep = 0 ∨ ep = 1) ∧
      rt = mkBufRt c U V w₀ n_max base ep ∧
      BufTrieMemRep base c U V w₀ n_max ep tr s.mem ∧
      leaf < tr.nodeAlloc ∧
      tr.itemAlloc < qEpochWhp n_max ∧
      tr.nodeLeafItem leaf ≤ tr.itemAlloc

theorem realizes_bufInsertLeafRt :
    Realizes .exact bufInsertLeafRtProg
      (WordEncoding.encode (α := (BufRt × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      BufInsertLeafPre
      (fun _ _ => 0) := by
  unfold bufInsertLeafRtProg
  have hrp := realizesBounded_readPackedGen.toRealizes
  have hfr := realizes_bufInsertFreshRt
  have hup := realizes_bufInsertUpdRt
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨⟨rt, leaf⟩, ⟨b, loc⟩⟩
    obtain ⟨c, U, V, w₀, n_max, base, ep, tr, henv, hep, rfl, hrep, hleaf, hia_lt, hli_le⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    have hna_max := hrep.1
    obtain ⟨_, _, _, _, htm_le, _⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have h6mt : 6 * maxTrieNodesWhp c n_max ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans htm_le
    have hrep_li : readPacked (base + brOffMeta (mkBufRt c U V w n_max base ep))
        (globalPtrBits n_max) w s.mem (4 * leaf + 2) = tr.nodeLeafItem leaf := by
      have hm := hrep.2.2.2.2.2.2.1 leaf hleaf
      rcases hep with rfl | rfl <;> exact hm.1
    have hmem_ia : s.mem (base + brHdrIA (mkBufRt c U V w n_max base ep)) = tr.itemAlloc := by
      have hi := hrep.2.2.2.1
      rcases hep with rfl | rfl <;> exact hi
    first
    | (dsimp only; exact rt_meta_safe henv hep (by omega))
    | (simp only [hcs] at *
       simp only [mkBufRt, brBase, brOffMeta, brGBits, brW, brMaxNodes, brHdrIA, brQEp,
         clientResult_readPackedGen] at *
       rw [hrep_li] at *
       rw [hmem_ia] at *
       have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
       first
       | exact henv.fits_of_le_n_max (by omega)
       | exact ⟨c, U, V, w, n_max, base, ep, henv, hep, rfl⟩
       | omega)

theorem bufInsertLeafRtProg_spec {c U V w n_max base ep leaf b loc : ℕ}
    {tr1 : BufTrie} {s1 : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hrep : BufTrieMemRep base c U V w n_max ep tr1 s1.mem)
    (hlf_lt : leaf < tr1.nodeAlloc)
    (hia_lt : tr1.itemAlloc < qEpochWhp n_max)
    (hli_le : tr1.nodeLeafItem leaf ≤ tr1.itemAlloc)
    (hb : b < numBucketsWhp n_max) (hloc : loc < totalLocalCoordsWhp n_max) :
    let rt := mkBufRt c U V w n_max base ep
    let prog := bufInsertLeafRtProg ((rt, leaf), (b, loc))
    let id1 := tr1.nodeLeafItem leaf
    let tr' : BufTrie :=
      if id1 = 0 then
        let id := tr1.itemAlloc
        { tr1 with
          itemAlloc := id + 1
          nodeLeafItem := Function.update tr1.nodeLeafItem leaf (id + 1)
          nodeActive := Function.update tr1.nodeActive leaf 1
          itemLeaf := Function.update tr1.itemLeaf id leaf
          itemBucket := Function.update tr1.itemBucket id b
          itemLoc := Function.update tr1.itemLoc id loc }
      else
        let id := id1 - 1
        { tr1 with
          nodeActive := Function.update tr1.nodeActive leaf 1
          itemBucket := Function.update tr1.itemBucket id b
          itemLoc := Function.update tr1.itemLoc id loc }
    let s' := (Memory.spec 0).clientState s1 prog
    s'.frontier = s1.frontier ∧
    memoryCost prog s1 ≤ 24 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s1 prog ∧
    BufTrieMemRep base c U V w n_max ep tr' s'.mem ∧
    BufEpFrame base c U V w n_max ep s1.mem s'.mem := by
  have hth := henv.2.2.2.1
  have hw := henv.2.1
  have hgk := globalPtrBits_le_of_lt_pow henv.2.2.2.2.1 henv.2.2.2.2.2.1
  set rt := mkBufRt c U V w n_max base ep
  have hd : BufRtDisj c w n_max rt := rt_disj_le c U V w n_max base ep hep
  obtain ⟨-, hia_lt_sp, -, hm_seg, hi_seg⟩ : BufRtSegLe c U V w n_max base rt :=
      rt_seg_le c U V w n_max base ep hep
  obtain ⟨hM_ge, -, htl_lt, -, -, hmt_lt, hq_lt, -⟩ := large_bounds_lt_n_max hth
  have hM_le := henv.numBuckets_le_n_max
  obtain ⟨hna, hia, -, hhia, -, hpar, hlf, hit⟩ := bufTrieMemRep_iff_rt.mp hrep
  have hT := BufTables.of_rep hrep
  have hidx2 : 4 * leaf + 2 < 6 * maxTrieNodesWhp c n_max := by omega
  have hidx3 : 4 * leaf + 3 < 6 * maxTrieNodesWhp c n_max := by omega
  have h1_g : 1 < 2 ^ globalPtrBits n_max := lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  have hb_g : b < 2 ^ globalPtrBits n_max := lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  have hloc_g : loc < 2 ^ globalPtrBits n_max := lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  have hrd := CostBoundedStep.readPackedGen (F := base + largeSpaceWhp c U V w n_max) hw hidx2
    hm_seg (hlf leaf hlf_lt).1
  dsimp only
  unfold bufInsertLeafRtProg bufInsertFreshRtProg bufInsertUpdRtProg
  simp only [pure_bind]
  by_cases hid1 : tr1.nodeLeafItem leaf = 0
  · -- Fresh slot: allocate item `id := itemAlloc` and point `leaf` at it.
    rw [ite_eq_left hid1]
    set id := tr1.itemAlloc
    have hid1_fit : Fits w (id + 1) := henv.fits_of_le_n_max (by omega)
    have hid1_g : id + 1 < 2 ^ globalPtrBits n_max :=
      lt_two_pow_globalPtrBits_of_le_n_max (by omega)
    have hlf_g : leaf < 2 ^ globalPtrBits n_max := lt_two_pow_globalPtrBits_of_le_n_max (by omega)
    refine CostBoundedStep.runSpec (hrd.bind (.if_pos hid1
      ((CostBoundedStep.memRead hia_lt_sp hhia).bind
      ((CostBoundedStep.memWrite hia_lt_sp hid1_fit).bind
      ((CostBoundedStep.writePackedGen hw hgk hidx2 hm_seg).bind
      ((CostBoundedStep.writePackedGen hw hgk hidx3 hm_seg).bind
        (bufWriteItemTripleRtProg_step henv hep hia_lt))))))) (by norm_num) ?_
      ((((bufEpFrame_write_hdrIA hw hep).trans (bufEpFrame_writeMeta hw hep hidx2)).trans
        (bufEpFrame_writeMeta hw hep hidx3)).trans
        (((bufEpFrame_writeItems_lt3q hw hep (by omega)).trans
          (bufEpFrame_writeItems_lt3q hw hep (by omega))).trans
          (bufEpFrame_writeItems_lt3q hw hep (by omega))))
    -- Drop the layout facts so the `omega` calls on the table case splits below stay cheap.
    clear hrd hia_lt_sp hm_seg hi_seg hM_ge htl_lt hmt_lt hq_lt hM_le
    refine BufTables.bufTrieMemRep ((((((hT.writeHdrIA hd hw (id + 1)).writeMeta hd hw hidx2
      hid1_g).writeMeta hd hw hidx3 h1_g).writeItems hd hw (by omega) hlf_g).writeItems hd hw
      (by omega) hb_g).writeItems hd hw (by omega) hloc_g) hna
      (show id + 1 ≤ qEpochWhp n_max by omega) (fun _ _ _ _ => rfl)
      (fun u hu1 hu => ?_) (fun u hu => ?_) (fun j hj => ?_)
    · have := hpar u hu1 hu
      simp only [Function.update_apply]
      split_ifs <;> omega
    · have := hlf u hu
      simp only [Function.update_apply]
      split_ifs <;> omega
    · simp only [Function.update_apply] at hj ⊢
      split_ifs <;> first | omega | exact hit j (by omega)
  · -- Existing slot `id := nodeLeafItem leaf - 1`: reactivate it and overwrite its payload.
    rw [ite_eq_right hid1]
    have hiB3 : qEpochWhp n_max + (tr1.nodeLeafItem leaf - 1) < 3 * qEpochWhp n_max := by omega
    have hiL3 : 2 * qEpochWhp n_max + (tr1.nodeLeafItem leaf - 1) < 3 * qEpochWhp n_max := by
      omega
    have hiB : qEpochWhp n_max + (tr1.nodeLeafItem leaf - 1) < 6 * qEpochWhp n_max + 6 := by omega
    have hiL : 2 * qEpochWhp n_max + (tr1.nodeLeafItem leaf - 1) < 6 * qEpochWhp n_max + 6 := by
      omega
    refine CostBoundedStep.runSpec (hrd.bind (.if_neg hid1
      ((CostBoundedStep.writePackedGen hw hgk hidx3 hm_seg).bind
      ((CostBoundedStep.writePackedGen hw hgk hiB hi_seg).bind
        (CostBoundedStep.writePackedGen hw hgk hiL hi_seg))))) (by norm_num) ?_
      (((bufEpFrame_writeMeta hw hep hidx3).trans (bufEpFrame_writeItems_lt3q hw hep hiB3)).trans
        (bufEpFrame_writeItems_lt3q hw hep hiL3))
    rw [show brQEp rt = qEpochWhp n_max from rfl]
    -- Drop the layout facts so the `omega` calls on the table case splits below stay cheap.
    clear hrd hia_lt_sp hm_seg hi_seg hM_ge htl_lt hmt_lt hq_lt hM_le
    refine BufTables.bufTrieMemRep (((hT.writeMeta hd hw hidx3 h1_g).writeItems hd hw hiB
      hb_g).writeItems hd hw hiL hloc_g) hna hia (fun _ _ _ _ => rfl)
      (fun u hu1 hu => ?_) (fun u hu => ?_) (fun j hj => ?_)
    · have := hpar u hu1 hu
      simp only [Function.update_apply]
      split_ifs <;> omega
    · have := hlf u hu
      simp only [Function.update_apply]
      split_ifs <;> omega
    · have := hit j hj
      simp only [Function.update_apply] at hj ⊢
      split_ifs <;> omega

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
