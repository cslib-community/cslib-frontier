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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
import CslibFrontier.Tactic.Realize

/-!
# Parameter-Free `bufCheckSlotGenProg` Subroutine

Certified `O_c(1)` `bufCheckSlot` verification reading `itemBucket id`, `itemLoc id`, and
`nodeActive leaf` for a log entry `id` without mutating memory.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufCheckSlotGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufCheckSlotGenProg_spec`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_bufCheckSlotGen`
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

/-- Leaf check helper for `bufCheckSlot` (`d = ((rt, id), leaf)` with `id < qEp`,
`leaf < maxNodes`). -/
@[irreducible] private def bufCheckSlotLeafRtProg
    (d : (BufRt × ℕ) × ℕ) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let rt := d.1.1
  let id ← pure d.1.2
  let leaf ← pure d.2
  let idxLI ← pure (4 * leaf + 2)
  let li ← readPackedGenProg (((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxLI)
  let id1 ← pure (id + 1)
  if li = id1 then
    let idxAct ← pure (4 * leaf + 3)
    let act ← readPackedGenProg (((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idxAct)
    if act = 0 then
      pure (0, (0, 0))
    else
      bufReadItemPairRtProg (rt, id)
  else
    pure (0, (0, 0))

private theorem realizes_bufCheckSlotLeafRt :
    Realizes .exact bufCheckSlotLeafRtProg
      (WordEncoding.encode (α := (BufRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ => BufRtEnvGen w d.1.1 ∧ d.1.2 < brQEp d.1.1 ∧ d.2 < brMaxNodes d.1.1)
      (fun _ _ => 0) := by
  unfold bufCheckSlotLeafRtProg
  have hrp := realizes_readPackedGen
  have hrip := realizes_bufReadItemPairRt
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨⟨rt, id⟩, leaf⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hid, hleaf⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    dsimp only [mkBufRt, brQEp, brMaxNodes] at hid hleaf ⊢
    have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, htm_le, _⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have h6mt : 6 * maxTrieNodesWhp c n_max ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans htm_le
    simp only [hcs] at *
    first
    | exact henv.fits_of_le_n_max (by omega)
    | exact rt_meta_safe henv hep (by omega)
    | exact ⟨c, U, V, w, n_max, base, ep, henv, hep, rfl⟩
    | exact hid

/-- In-bounds helper for `bufCheckSlot` (`d = (rt, id)` with `id < qEp`). -/
@[irreducible] private def bufCheckSlotInBoundsRtProg
    (d : BufRt × ℕ) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let rt := d.1
  let id ← pure d.2
  let leaf ← readPackedGenProg (((brBase rt, brOffItems rt), (brGBits rt, brW rt)), id)
  let addrNA ← pure (brBase rt + brHdrNA rt)
  let na ← Memory.read addrNA
  if leaf < na then
    bufCheckSlotLeafRtProg ((rt, id), leaf)
  else
    pure (0, (0, 0))

private theorem realizes_bufCheckSlotInBoundsRt :
    Realizes .exact bufCheckSlotInBoundsRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d s => BufRtEnvGen w d.1 ∧ d.2 < brQEp d.1 ∧
        s.mem (brBase d.1 + brHdrNA d.1) ≤ brMaxNodes d.1)
      (fun _ _ => 0) := by
  unfold bufCheckSlotInBoundsRtProg
  have hrp := realizes_readPackedGen
  have hsl := realizes_bufCheckSlotLeafRt
  have hcs_p : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  have hcr_r : ∀ a s', (Memory.spec 0).clientResult s' (Memory.read a) = s'.mem a := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨rt, id⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hid, hna_le⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    dsimp only [mkBufRt, brQEp, brMaxNodes, brBase, brHdrNA] at hid hna_le ⊢
    obtain ⟨_, _, _, _, _, hq6_le⟩ := sublinear_table_bits_le hth
    have hg_pos := globalPtrBits_pos_of_large hth
    have h6q : 6 * qEpochWhp n_max + 6 ≤ n_max :=
      (Nat.le_mul_of_pos_right _ hg_pos).trans hq6_le
    have hna32 : brHdrNA (mkBufRt c U V w n_max base ep) < 32 :=
      (rt_disj_le c U V w n_max base ep hep).hdrNA_lt
    simp only [hcs_p, hcs_r, hcr_r] at *
    first
    | exact henv.fits_hdr_addr hna32
    | exact rt_items_safe henv hep (by omega)
    | exact ⟨c, U, V, w, n_max, base, ep, henv, hep, rfl⟩
    | exact hid
    | (dsimp only [mkBufRt, brMaxNodes, brBase, brHdrNA] at *; omega)

/-- Parameter-free `bufCheckSlot` (`d = (((cp, base), ep), id)`), returning `(0, (0, 0))` on `none`
and `(1, (b, loc))` on `some (b, loc)`. -/
@[irreducible] def bufCheckSlotGenProg (d : ((WhpCoreParams × ℕ) × ℕ) × ℕ) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let rt ← mkBufRtGenProg d.1
  let addrIA ← pure (brBase rt + brHdrIA rt)
  let ia ← Memory.read addrIA
  if d.2 < ia then
    bufCheckSlotInBoundsRtProg (rt, d.2)
  else
    pure (0, (0, 0))

theorem bufCheckSlotGenProg_spec {c U V w n_max base ep id : ℕ}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hrep : BufTrieMemRep base c U V w n_max ep tr s.mem)
    (hv : ValidBufTrie (cTabWhp c) (bCharWhp n_max) tr mapFn) :
    let prog := bufCheckSlotGenProg (((mkWhpCoreParams c U V w n_max, base), ep), id)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (match bufCheckSlot tr id with
       | none => (0, (0, 0))
       | some (b, loc) => (1, (b, loc))) ∧
    memoryCost prog s ≤ 12 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hw := henv.2.1
  obtain ⟨hna_lt_sp, hia_lt_sp, -, hm_seg, hi_seg⟩ := rt_seg_le c U V w n_max base ep hep
  obtain ⟨hna_max, hia_le, hmem_na, hmem_ia, -, -, hrep_meta, hrep_items⟩ :=
    bufTrieMemRep_iff_rt.mp hrep
  -- Every run builds the table layout and reads `itemAlloc` first.
  have hrt := CostBoundedStep.of (mkBufRtGenProg_spec (c := c) (U := U) (V := V) (w := w)
    (n_max := n_max) (base := base) (ep := ep) henv.2.2.2.1 s)
  have hia := CostBoundedStep.memRead (w := w) hia_lt_sp hmem_ia
  unfold bufCheckSlotGenProg bufCheckSlotInBoundsRtProg bufCheckSlotLeafRtProg
  simp only [pure_bind]
  by_cases hid : id < tr.itemAlloc
  swap
  · exact (hrt.bind (hia.bind (.if_neg hid (.pure s _)))).toSpec
      (by simp [bufCheckSlot, hid]) (by norm_num)
  obtain ⟨hlf_r, hb_r, hloc_r⟩ := hrep_items id hid
  have hlf := CostBoundedStep.readPackedGen hw (show id < 6 * qEpochWhp n_max + 6 by omega)
    hi_seg hlf_r
  have hna := CostBoundedStep.memRead (w := w) hna_lt_sp hmem_na
  by_cases hleaf : tr.itemLeaf id < tr.nodeAlloc
  swap
  · exact (hrt.bind (hia.bind (.if_pos hid (hlf.bind (hna.bind (.if_neg hleaf
      (.pure s _))))))).toSpec
      (by simp [bufCheckSlot, hid, hv.bounds.2.1 _ (Nat.not_lt.mp hleaf)]) (by norm_num)
  obtain ⟨hli, hact⟩ := hrep_meta _ hleaf
  have hpair : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (bufReadItemPairRtProg (mkBufRt c U V w n_max base ep, id)) s
      (1, (tr.itemBucket id, tr.itemLoc id)) 4 := by
    rw [bufReadItemPairRtProg_eq]
    simp only [pure_bind]
    exact .mono ((CostBoundedStep.readPackedGen hw (by omega) hi_seg hb_r).bind
      ((CostBoundedStep.readPackedGen hw (by omega) hi_seg hloc_r).bind (.pure s _))) le_rfl
  -- The flag word is read raw; it is `nodeActive` once the slot check has passed.
  refine (hrt.bind (hia.bind (.if_pos hid (hlf.bind (hna.bind (.if_pos hleaf
    ((CostBoundedStep.readPackedGen hw (by omega) hm_seg hli).bind (.ite
      ((CostBoundedStep.readPackedGen hw (by omega) hm_seg rfl).bind
        (.ite ((CostBoundedStep.pure s _).mono (Nat.zero_le _)) hpair))
      ((CostBoundedStep.pure s _).mono (Nat.zero_le _)))))))))).toSpec ?_ (by norm_num)
  by_cases hli1 : tr.nodeLeafItem (tr.itemLeaf id) = id + 1
  · by_cases ha : tr.nodeActive (tr.itemLeaf id) = 0 <;>
      simp [bufCheckSlot, hid, hli1, hact (by omega), ha]
  · simp [bufCheckSlot, hid, hli1]

theorem realizes_bufCheckSlotGen :
    Realizes .exact bufCheckSlotGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      BufReadGenPre
      (fun _ _ => 0) := by
  unfold bufCheckSlotGenProg
  have hmrt := realizes_mkBufRtGen
  have hsib := realizes_bufCheckSlotInBoundsRt
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  have hcr_r : ∀ a s', (Memory.spec 0).clientResult s' (Memory.read a) = s'.mem a := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨⟨⟨cp, base⟩, ep⟩, id⟩
    obtain ⟨c, U, V, w₀, n_max, tr, mapFn, henv, rfl, hep, hrep, _⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    obtain ⟨hrt_st, hrt_res, _, _⟩ := mkBufRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) (ep := ep) hth s
    have hia32 : brHdrIA (mkBufRt c U V w n_max base ep) < 32 :=
      (rt_disj_le c U V w n_max base ep hep).hdrIA_lt
    have hmem_na : s.mem (base + brHdrNA (mkBufRt c U V w n_max base ep)) = tr.nodeAlloc := by
      have hn := hrep.2.2.1; rcases hep with rfl | rfl <;> exact hn
    have hmem_ia : s.mem (base + brHdrIA (mkBufRt c U V w n_max base ep)) = tr.itemAlloc := by
      have hi := hrep.2.2.2.1; rcases hep with rfl | rfl <;> exact hi
    simp only [hrt_st, hrt_res, hcs_r, hcr_r] at *
    first
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact henv.fits_hdr_addr hia32
    | exact ⟨c, U, V, w, n_max, base, ep, henv, hep, rfl⟩
    | (dsimp only [mkBufRt, brBase, brHdrIA, brHdrNA] at hmem_ia hmem_na
       simp only [mkBufRt, brBase, brHdrIA, brQEp, brHdrNA, brMaxNodes, hmem_na] at *
       simp only [hmem_ia] at *
       have := hrep.1
       have := hrep.2.1
       omega)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
