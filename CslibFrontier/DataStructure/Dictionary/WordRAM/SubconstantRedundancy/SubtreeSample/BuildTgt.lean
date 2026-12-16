/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.BucketRank
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ItemBuf
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Target Permutation Array Construction for Subtree Sampling

Word-RAM loop constructing the target-index permutation array `tgt[0 .. len - 1]` from packed
exclusive bucket prefix sums over `ItemBufEnv` and `SeedSampleBase.BucketCntEnv`. In
[LiLiangYuZhou2024] (`arXiv:2310.20536v1`, Section 5.5, Algorithm 4, line 6), keys in a node's
slice are distributed to child buckets; this formalization implements that redistribution by
building the stable target-index array `tgt[i] := (bucketRankPerm bkt i).val` in
`cost ≤ 12 * e.len` memory operations (`O(memoryCost + 1)` native Word-RAM instructions,
`¬ReadsWidth`):

1. **`BuildTgtEnv` (`15`-word `WordEncoding`)**: pairs `ItemBufEnv` (`5` words) and `BucketCntEnv`
   (`5` words) with slice parameters `(lo, len, baseChild, tgtBitOff, ptrBits)`.
2. **`buildTgtPermLoopProg`, `BuildTgtPermLoopPre`**: non-exposed `@[irreducible]` loop reading
   each item's bucket offset `b = f3[lo + i] - baseChild`, storing `tgt[i] := cnt[b]`, and
   incrementing `cnt[b]`, certified with `realizes_buildTgtPermLoop` (`Realizes .exact`) and
   `buildTgtPermLoop_spec` (`Memory.FramedTriple`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.BuildTgtEnv`,
  `encBuildTgtEnv`: `15`-word parameter record and `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.BuildTgtPermLoopPre`,
  `buildTgtPermLoopProg`: safety domain and parameter-free target-permutation builder loop.

## Main results

* `realizes_buildTgtPermLoop`: parameter-free `Realizes .exact` certificate for
  `buildTgtPermLoopProg` (`¬ReadsWidth`).
* `buildTgtPermLoop_spec`: `Memory.FramedTriple` functional specification (`cost ≤ 12 * e.len`),
  producing `tgt[i] = (bucketRankPerm bkt i).val` in
  `[e.tgtBitOff, e.tgtBitOff + e.len * e.ptrBits)`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase

/-! ## Section 1: `BuildTgtEnv` and Step Program -/

/-- Environment for constructing the target-index permutation array `tgt[0 .. len - 1]` mapping
item `i` with child bucket `b = f3[lo + i] - baseChild` to `tgt[i] := cnt[b]++`. -/
structure BuildTgtEnv where
  /-- Packed item buffer descriptor. -/
  buf : ItemBufEnv
  /-- Packed bucket-count array descriptor. -/
  cnt : BucketCntEnv
  /-- Starting record index of the item slice `[lo, lo + len)`. -/
  lo : ℕ
  /-- Number of records in the item slice `[lo, lo + len)`. -/
  len : ℕ
  /-- Base child node index subtracted from field `3` to obtain bucket index `b`. -/
  baseChild : ℕ
  /-- Bit offset of the `len`-entry `ptrBits`-wide target index array `tgt`. -/
  tgtBitOff : ℕ
  /-- Bit width of each target index in `tgt` (`1 ≤ ptrBits ≤ w`). -/
  ptrBits : ℕ
  deriving DecidableEq

/-- Faithful `15`-word register encoding of `BuildTgtEnv`. -/
word_enc_structure encBuildTgtEnv : BuildTgtEnv where
  buf : encItemBufEnv,
  cnt : encBucketCntEnv,
  lo : wordWords,
  len : wordWords,
  baseChild : wordWords,
  tgtBitOff : wordWords,
  ptrBits : wordWords

instance : WordEncoding BuildTgtEnv := ⟨15, encBuildTgtEnv⟩

private def buildTgtPermStepProg : BuildTgtEnv × ℕ → Memory.Prog ℕ
  | (e, i) => do
    let uNext ← readBitsAtGenProg
      ⟨e.buf.streamBase, itemSlotBitOff e.buf (e.lo + i) + 3 * e.buf.fieldBits,
        e.buf.fieldBits, e.buf.w⟩
    let b := uNext - e.baseChild
    let cOff := e.cnt.cntBitOff + b * e.cnt.cntBits
    let pos ← readBitsAtGenProg ⟨e.cnt.streamBase, cOff, e.cnt.cntBits, e.cnt.w⟩
    writeBitsAtGenProg
      (⟨e.buf.streamBase, e.tgtBitOff + i * e.ptrBits, e.ptrBits, e.buf.w⟩, pos)
    writeBitsAtGenProg (⟨e.cnt.streamBase, cOff, e.cnt.cntBits, e.cnt.w⟩, pos + 1)
    pure (i + 1)

private def BuildTgtPermStepPre (w : ℕ) : BuildTgtEnv × ℕ → Memory.State → Prop
  | (e, i), s =>
    ∃ totalBits cap,
      ItemBufValid w totalBits cap e.buf s ∧
      BucketCntValid w totalBits e.cnt s ∧
      e.lo + e.len ≤ cap ∧ i < e.len ∧
      1 ≤ e.ptrBits ∧ e.ptrBits ≤ w ∧
      e.tgtBitOff + e.len * e.ptrBits ≤ totalBits ∧
      (let uNext := readBitsAt e.buf.streamBase
        (itemSlotBitOff e.buf (e.lo + i) + 3 * e.buf.fieldBits) e.buf.fieldBits w s.mem
       e.baseChild ≤ uNext ∧ uNext - e.baseChild < e.cnt.numBuckets ∧
       readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + (uNext - e.baseChild) * e.cnt.cntBits)
         e.cnt.cntBits w s.mem + 1 < 2 ^ e.cnt.cntBits)

private theorem buildTgtStep_buf_bounds {w totalBits cap i : ℕ} {e : BuildTgtEnv}
    {s : Memory.State} (he : ItemBufValid w totalBits cap e.buf s)
    (hlo : e.lo + e.len ≤ cap) (hi : i < e.len)
    (hpb1 : 1 ≤ e.ptrBits) (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits) :
    e.buf.w = w ∧ 0 < w ∧ e.buf.fieldBits ≤ w ∧
    itemSlotBitOff e.buf (e.lo + i) + 3 * e.buf.fieldBits < totalBits ∧
    e.buf.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
    e.tgtBitOff + i * e.ptrBits < totalBits ∧
    Fits w (itemSlotBitOff e.buf (e.lo + i) + 3 * e.buf.fieldBits) ∧
    Fits w (e.tgtBitOff + i * e.ptrBits) ∧ Fits w (i + 1) ∧ Fits w (e.lo + i) := by
  obtain ⟨hew, hfb1, hfbw, hst, hbd, hfit_tb, hfr⟩ := he
  dsimp only [itemSlotBitOff]
  have hlen_le : i + 1 ≤ e.len := hi
  have hlen_mul : e.len ≤ e.len * e.ptrBits := Nat.le_mul_of_pos_right _ hpb1
  have hi_bd : e.buf.itemsBitOff + (e.lo + i) * e.buf.stride + 3 * e.buf.fieldBits <
      totalBits := by stride_omega
  have ht_bd : e.tgtBitOff + i * e.ptrBits < totalBits := by stride_omega
  have hi1_bd : i + 1 ≤ totalBits := by stride_omega
  have hloi_bd : e.lo + i ≤ cap * e.buf.stride := by stride_omega
  exact ⟨hew, by omega, hfbw, hi_bd, hfr, ht_bd, by fits, by fits, by fits, by fits⟩

private theorem realizes_buildTgtPermStep :
    Realizes .exact buildTgtPermStepProg
      (WordEncoding.encode (α := BuildTgtEnv × ℕ))
      (WordEncoding.encode (α := ℕ))
      BuildTgtPermStepPre (fun _ _ => 0) := by
  unfold buildTgtPermStepProg
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨e, i⟩
    obtain ⟨totalBits, cap, he, hce, hlo, hi_lt, hpb1, hpbw, htbd, hbc_le, hb_lt, hpos_lt⟩ := h
    obtain ⟨hew, hw, hfbw, huf_lt, hfr, htg_lt, hfit_uf, hfit_tg, hfit_i1, hfit_loi⟩ :=
      buildTgtStep_buf_bounds he hlo hi_lt hpb1 htbd
    obtain ⟨hcew, _, hcbw, hcnt_lt, hcfr, hfit_cnt, _⟩ := hce.step_bounds hb_lt
    have hpow_c : 2 ^ e.cnt.cntBits ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hcbw
    have hu_eq : readBitsAt e.buf.streamBase
        (itemSlotBitOff e.buf (e.lo + i) + 3 * e.buf.fieldBits) e.buf.fieldBits e.buf.w s.mem =
        readBitsAt e.buf.streamBase
          (itemSlotBitOff e.buf (e.lo + i) + 3 * e.buf.fieldBits) e.buf.fieldBits w s.mem := by
      rw [hew]
    have hbc_le' : e.baseChild ≤ readBitsAt e.buf.streamBase
        (itemSlotBitOff e.buf (e.lo + i) + 3 * e.buf.fieldBits) e.buf.fieldBits e.buf.w s.mem :=
      hew ▸ hbc_le
    have hpos' : readBitsAt e.cnt.streamBase (e.cnt.cntBitOff +
        (readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + i) + 3 * e.buf.fieldBits)
          e.buf.fieldBits w s.mem - e.baseChild) * e.cnt.cntBits) e.cnt.cntBits e.cnt.w s.mem +
        1 < 2 ^ e.cnt.cntBits := hcew.symm ▸ hpos_lt
    repeat rw [clientState_writeBitsAtGenProg] at *
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    first
      | exact hfit_uf
      | exact ⟨totalBits, hew, hw, hfbw, huf_lt, hfr⟩
      | exact hbc_le'
      | (rw [hu_eq]; fits)
      | (rw [hu_eq]
         exact ⟨totalBits, hcew, hw, hcbw, hcnt_lt, hcfr⟩)
      | exact hfit_tg
      | (rw [hu_eq]
         exact hpos'.trans_le hpow_c)
      | exact ⟨totalBits, hew, hw, hpbw, htg_lt, hfr⟩
      | exact hfit_i1
      | exact hfit_loi

/-! ## Section 2: Target-Permutation Loop and Functional Specification -/

/-- Safety domain for `buildTgtPermLoopProg`. -/
def BuildTgtPermLoopPre (w : ℕ) : (BuildTgtEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, i), fuel), s =>
    iterationSafe buildTgtPermStepProg BuildTgtPermStepPre w e fuel i s

/-- Iterated target-permutation builder loop over `fuel` items starting at index `i`. -/
@[irreducible] def buildTgtPermLoopProg : (BuildTgtEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, i), fuel) => iterate buildTgtPermStepProg e fuel i

/-- Parameter-free `Realizes .exact` certificate for `buildTgtPermLoopProg`. -/
theorem realizes_buildTgtPermLoop :
    Realizes .exact buildTgtPermLoopProg
      (WordEncoding.encode (α := (BuildTgtEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      BuildTgtPermLoopPre (fun _ _ => 0) := by
  unfold buildTgtPermLoopProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := BuildTgtEnv))
    (WordEncoding.encode (α := ℕ)) realizes_buildTgtPermStep fun ⟨_, _⟩ _ => by
      dsimp only [buildTgtPermStepProg]
      prog_cost [memoryCost_readBitsAtGenProg, memoryCost_writeBitsAtGenProg]

private def seen {len numB : ℕ} (bkt : Fin len → Fin numB) (i : ℕ) (b : Fin numB) : ℕ :=
  (Finset.univ.filter fun j : Fin len => j.val < i ∧ bkt j = b).card

private theorem seen_succ {len numB : ℕ} (bkt : Fin len → Fin numB) (i : Fin len)
    (b : Fin numB) :
    seen bkt (i.val + 1) b = if b = bkt i then seen bkt i.val b + 1 else seen bkt i.val b := by
  dsimp only [seen]
  by_cases hbi : b = bkt i
  · subst hbi
    rw [ite_eq_left rfl, ← Finset.card_insert_of_notMem (a := i) (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, false_and,
        not_false_eq_true])]
    congr 1
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => (eq_or_ne j i).imp_right fun hne =>
      ⟨by have := Fin.val_ne_of_ne hne; omega, h2⟩,
      Or.rec (fun h => h ▸ ⟨Nat.lt_succ_self _, rfl⟩) fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
  · rw [ite_eq_right hbi]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
    have hne : j.val ≠ i.val := fun h => hbi (h2 ▸ congrArg bkt (Fin.ext h))
    omega

private theorem buildTgtPermStep_ft {w totalBits cap i pos : ℕ} {e : BuildTgtEnv}
    {s : Memory.State} (he : ItemBufValid w totalBits cap e.buf s)
    (hce : BucketCntValid w totalBits e.cnt s) (hsb : e.cnt.streamBase = e.buf.streamBase)
    (hwf : Memory.WellFormed w s) (hlo : e.lo + e.len ≤ cap) (hi : i < e.len)
    (hpb1 : 1 ≤ e.ptrBits) (hpbw : e.ptrBits ≤ w)
    (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits) (b : Fin e.cnt.numBuckets)
    (hu : readBitsAt e.buf.streamBase
      (itemSlotBitOff e.buf (e.lo + i) + 3 * e.buf.fieldBits) e.buf.fieldBits w s.mem =
      e.baseChild + b.val)
    (hpos : readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits)
      e.cnt.cntBits w s.mem = pos) :
    let mem1 := writeBitsAt e.buf.streamBase (e.tgtBitOff + i * e.ptrBits) e.ptrBits w s.mem pos
    let mem2 := writeBitsAt e.buf.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits)
      e.cnt.cntBits w mem1 (pos + 1)
    Memory.FramedTriple w s (buildTgtPermStepProg (e, i)) 12
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = i + 1 ∧ t = { mem := mem2, frontier := s.frontier } := by
  obtain ⟨rfl, hw, hfbw, huf_lt, hfr, htg_lt, _, _, _, _⟩ :=
    buildTgtStep_buf_bounds he hlo hi hpb1 htbd
  obtain ⟨hcew, _, hcbw, hcnt_lt, _, _, _⟩ := hce.step_bounds b.isLt
  have hrf1 := (readBitsAtGenProg_framedTriple
    (a := ⟨e.buf.streamBase, itemSlotBitOff e.buf (e.lo + i) + 3 * e.buf.fieldBits,
      e.buf.fieldBits, e.buf.w⟩) rfl hw huf_lt hfr).mono
    (Q' := fun r t => r = e.baseChild + b.val ∧ t = s) le_rfl
    fun _ _ ⟨hr, ht⟩ => ⟨hr.trans hu, ht⟩
  have hrf2 := (readBitsAtGenProg_framedTriple
    (a := ⟨e.buf.streamBase, e.cnt.cntBitOff + b.val * e.cnt.cntBits, e.cnt.cntBits, e.cnt.w⟩)
    hcew hw hcnt_lt hfr).mono (Q' := fun r t => r = pos ∧ t = s) le_rfl
    fun _ _ ⟨hr, ht⟩ => ⟨hr.trans (hsb ▸ hpos), ht⟩
  have hwf1 := writeBitsAtGenProg_framedTriple_unit (w := e.buf.w) (base := e.buf.streamBase)
    (endBit := totalBits) (bitPos := e.tgtBitOff + i * e.ptrBits) (width := e.ptrBits)
    (val := pos) hpbw htg_lt hwf hfr
  let mem1 := writeBitsAt e.buf.streamBase (e.tgtBitOff + i * e.ptrBits)
    e.ptrBits e.buf.w s.mem pos
  let mem2 := writeBitsAt e.buf.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits)
    e.cnt.cntBits e.buf.w mem1 (pos + 1)
  have hwf2 := (writeBitsAtGenProg_framedTriple
    (a := ⟨e.buf.streamBase, e.cnt.cntBitOff + b.val * e.cnt.cntBits, e.cnt.cntBits, e.cnt.w⟩)
    (val := pos + 1) hcew hcbw hcnt_lt
    (hwf.writeBitsAt (base := e.buf.streamBase) (bitPos := e.tgtBitOff + i * e.ptrBits) hpbw pos)
    hfr).mono (Q' := fun r t => r = () ∧ t = { mem := mem2, frontier := s.frontier })
    le_rfl fun _ _ h => ⟨rfl, h⟩
  unfold buildTgtPermStepProg
  framed_triple [Nat.add_sub_cancel_left, hsb]

private theorem writeTgtCnt_disjoint {w base tOff tLen tBits cOff cLen cBits off width i pos : ℕ}
    {b val : ℕ} {mem : ℕ → ℕ} (hw : 0 < w)
    (ht_lt : (i + 1) * tBits ≤ tLen * tBits) (hc_lt : (b + 1) * cBits ≤ cLen * cBits)
    (ht_disj : off + width ≤ tOff ∨ tOff + tLen * tBits ≤ off)
    (hc_disj : off + width ≤ cOff ∨ cOff + cLen * cBits ≤ off) :
    let mem1 := writeBitsAt base (tOff + i * tBits) tBits w mem pos
    let mem2 := writeBitsAt base (cOff + b * cBits) cBits w mem1 val
    readBitsAt base off width w mem2 = readBitsAt base off width w mem := by
  have h1 := readBitsAt_writeBitsAt_of_disjoint (base := base) (bitPos := cOff + b * cBits)
    (k := cBits) (bitPos' := off) (k' := width) hw
    (by rcases hc_disj with h | h <;> [right; left] <;> stride_omega)
    (writeBitsAt base (tOff + i * tBits) tBits w mem pos) val
  have h2 := readBitsAt_writeBitsAt_of_disjoint (base := base) (bitPos := tOff + i * tBits)
    (k := tBits) (bitPos' := off) (k' := width) hw
    (by rcases ht_disj with h | h <;> [right; left] <;> stride_omega) mem pos
  exact h1.trans h2

private theorem writeTgtCnt_tgt_eq {w base tOff tLen tBits cOff cLen cBits k pos : ℕ}
    {b : ℕ} {mem : ℕ → ℕ} {perm : Fin tLen → ℕ} (hw : 0 < w)
    (ht_disj : ∀ j : Fin tLen,
      tOff + j.val * tBits + tBits ≤ cOff ∨ cOff + cLen * cBits ≤ tOff + j.val * tBits)
    (hpos_lt : pos < 2 ^ tBits) (hb_lt : (b + 1) * cBits ≤ cLen * cBits)
    (htg : ∀ j : Fin tLen, j.val < k → readBitsAt base (tOff + j.val * tBits) tBits w mem = perm j)
    (j : Fin tLen) (hj : j.val < k + 1) (hk : k < tLen) (hpk : pos = perm ⟨k, hk⟩) :
    let mem1 := writeBitsAt base (tOff + k * tBits) tBits w mem pos
    let mem2 := writeBitsAt base (cOff + b * cBits) cBits w mem1 (pos + 1)
    readBitsAt base (tOff + j.val * tBits) tBits w mem2 = perm j := by
  dsimp only
  rw [readBitsAt_writeBitsAt_of_disjoint hw
    (by rcases ht_disj j with h | h <;> [right; left] <;> stride_omega)]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by stride_omega))]
    exact htg j hlt
  · rw [Fin.eta] at hpk
    rw [← hpk]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hpos_lt

private theorem writeTgtCnt_cnt_eq {w base tOff tLen tBits cOff cBits : ℕ}
    {numB len k pos : ℕ} {mem : ℕ → ℕ} (bkt : Fin len → Fin numB) (hk : k < len)
    (hw : 0 < w) (hpos1 : pos + 1 < 2 ^ cBits) (ht_lt : (k + 1) * tBits ≤ tLen * tBits)
    (htc : tOff + tLen * tBits ≤ cOff ∨ cOff + numB * cBits ≤ tOff)
    (hcnt : ∀ c : Fin numB,
      readBitsAt base (cOff + c.val * cBits) cBits w mem = bucketPrefix bkt c + seen bkt k c)
    (hp : pos = bucketPrefix bkt (bkt ⟨k, hk⟩) + seen bkt k (bkt ⟨k, hk⟩)) (c : Fin numB) :
    let mem1 := writeBitsAt base (tOff + k * tBits) tBits w mem pos
    let mem2 := writeBitsAt base (cOff + (bkt ⟨k, hk⟩).val * cBits) cBits w mem1 (pos + 1)
    readBitsAt base (cOff + c.val * cBits) cBits w mem2 =
      bucketPrefix bkt c + seen bkt (k + 1) c := by
  dsimp only
  rw [seen_succ bkt ⟨k, hk⟩ c]
  by_cases hcb : c = bkt ⟨k, hk⟩
  · subst hcb
    rw [ite_eq_left rfl, ← Nat.add_assoc, ← hp]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hpos1
  · rw [ite_eq_right hcb]
    have hne : c.val ≠ (bkt ⟨k, hk⟩).val := fun h => hcb (Fin.ext h)
    rw [readBitsAt_writeBitsAt_of_disjoint hw
      (by rcases lt_or_gt_of_ne hne with h | h <;> [right; left] <;> stride_omega)]
    rw [readBitsAt_writeBitsAt_of_disjoint hw
      (by rcases htc with h | h <;> [left; right] <;> stride_omega)]
    exact hcnt c

private theorem read_f3_of_disjoint {e : BuildTgtEnv} {s s₀ : Memory.State} {k v : ℕ}
    (hst : e.buf.stride = 6 * e.buf.fieldBits + 1) (hfb : 1 ≤ e.buf.fieldBits) (hk : k < e.len)
    (hbi : e.buf.itemsBitOff + (e.lo + e.len) * e.buf.stride ≤ e.tgtBitOff ∨
      e.tgtBitOff + e.len * e.ptrBits ≤ e.buf.itemsBitOff + e.lo * e.buf.stride)
    (hbc : e.buf.itemsBitOff + (e.lo + e.len) * e.buf.stride ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤
        e.buf.itemsBitOff + e.lo * e.buf.stride)
    (hout : ∀ off width,
      (off + width ≤ e.tgtBitOff ∨ e.tgtBitOff + e.len * e.ptrBits ≤ off) →
      (off + width ≤ e.cnt.cntBitOff ∨
        e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ off) →
      readBitsAt e.buf.streamBase off width e.buf.w s.mem =
        readBitsAt e.buf.streamBase off width e.buf.w s₀.mem)
    (hf3 : readBitsAt e.buf.streamBase
      (itemSlotBitOff e.buf (e.lo + k) + 3 * e.buf.fieldBits) e.buf.fieldBits e.buf.w s₀.mem = v) :
    readBitsAt e.buf.streamBase
      (itemSlotBitOff e.buf (e.lo + k) + 3 * e.buf.fieldBits) e.buf.fieldBits e.buf.w s.mem =
      v := by
  dsimp only [itemSlotBitOff] at *
  refine (hout _ _ ?_ ?_).trans hf3
  · rcases hbi with h | h <;> [left; right] <;> stride_omega
  · rcases hbc with h | h <;> [left; right] <;> stride_omega

/-- Functional specification for `buildTgtPermLoopProg ((e, 0), e.len)`: starting from exclusive
bucket prefix sums in `e.cnt`, fills `tgt[i] := (bucketRankPerm bkt i).val` in
`[e.tgtBitOff, e.tgtBitOff + e.len * e.ptrBits)` with `cost ≤ 12 * e.len` confined to
`[e.buf.streamBase, e.buf.streamBase + packedWords totalBits 1 w)`. -/
theorem buildTgtPermLoop_spec {w totalBits cap : ℕ} {e : BuildTgtEnv} {s₀ : Memory.State}
    (he : ItemBufValid w totalBits cap e.buf s₀)
    (hce : BucketCntValid w totalBits e.cnt s₀)
    (hwf₀ : Memory.WellFormed w s₀) (hsb : e.cnt.streamBase = e.buf.streamBase)
    (hlo_len : e.lo + e.len ≤ cap) (hpb1 : 1 ≤ e.ptrBits) (hpbw : e.ptrBits ≤ w)
    (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits)
    (hdisj_bi : e.buf.itemsBitOff + (e.lo + e.len) * e.buf.stride ≤ e.tgtBitOff ∨
      e.tgtBitOff + e.len * e.ptrBits ≤ e.buf.itemsBitOff + e.lo * e.buf.stride)
    (hdisj_bc : e.buf.itemsBitOff + (e.lo + e.len) * e.buf.stride ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤
        e.buf.itemsBitOff + e.lo * e.buf.stride)
    (hdisj_tc : e.tgtBitOff + e.len * e.ptrBits ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ e.tgtBitOff)
    (hlen_c : e.len < 2 ^ e.cnt.cntBits) (hlen_p : e.len ≤ 2 ^ e.ptrBits)
    (bkt : Fin e.len → Fin e.cnt.numBuckets)
    (hf3 : ∀ i : Fin e.len,
      readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + i.val) + 3 * e.buf.fieldBits)
        e.buf.fieldBits w s₀.mem = e.baseChild + (bkt i).val)
    (hpref₀ : ∀ b : Fin e.cnt.numBuckets,
      readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits)
        e.cnt.cntBits w s₀.mem = bucketPrefix bkt b) :
    let prog := buildTgtPermLoopProg ((e, 0), e.len)
    let S := Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)
    BuildTgtPermLoopPre w ((e, 0), e.len) s₀ ∧
    Memory.FramedTriple w s₀ prog (12 * e.len) S fun _ s' =>
      s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      (∀ i : Fin e.len,
        readBitsAt e.buf.streamBase (e.tgtBitOff + i.val * e.ptrBits) e.ptrBits w s'.mem =
          (bucketRankPerm bkt i).val) ∧
      (∀ off width,
        (off + width ≤ e.tgtBitOff ∨ e.tgtBitOff + e.len * e.ptrBits ≤ off) →
        (off + width ≤ e.cnt.cntBitOff ∨
          e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ off) →
        readBitsAt e.buf.streamBase off width w s'.mem =
          readBitsAt e.buf.streamBase off width w s₀.mem) := by
  obtain ⟨rfl, hfb1, hfbw, hst, hbd, hfit_tb, hfr⟩ := he
  obtain ⟨hcew, hcb1, hcbw, _, hcbd, hcfr⟩ := hce
  have hw : 0 < e.buf.w := by omega
  let inv (k i : ℕ) (s : Memory.State) : Prop :=
    i = k ∧ s.frontier = s₀.frontier ∧ Memory.WellFormed e.buf.w s ∧
    (∀ j : Fin e.len, j.val < k →
      readBitsAt e.buf.streamBase (e.tgtBitOff + j.val * e.ptrBits) e.ptrBits e.buf.w s.mem =
        (bucketRankPerm bkt j).val) ∧
    (∀ b : Fin e.cnt.numBuckets,
      readBitsAt e.buf.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits) e.cnt.cntBits
        e.buf.w s.mem = bucketPrefix bkt b + seen bkt k b) ∧
    (∀ off width,
      (off + width ≤ e.tgtBitOff ∨ e.tgtBitOff + e.len * e.ptrBits ≤ off) →
      (off + width ≤ e.cnt.cntBitOff ∨
        e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ off) →
      readBitsAt e.buf.streamBase off width e.buf.w s.mem =
        readBitsAt e.buf.streamBase off width e.buf.w s₀.mem)
  unfold buildTgtPermLoopProg
  refine Memory.FramedTriple.iterate inv
    ⟨rfl, rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _),
      fun b => by simpa only [seen, Nat.not_lt_zero, false_and, Finset.filter_false,
        Finset.card_empty, Nat.add_zero, hsb] using hpref₀ b,
      fun _ _ _ _ => rfl⟩
    (fun k hk i s ⟨hi, hsfr, hwf, htg, hcnt, hout⟩ _ => by
      subst i
      let iF : Fin e.len := ⟨k, hk⟩
      let b : Fin e.cnt.numBuckets := bkt iF
      set pos := bucketPrefix bkt b + seen bkt k b
      have hpos_lt : pos < e.len := by
        have h1 : seen bkt k b < bucketCount bkt b := bucketRank_lt_count bkt iF
        have h2 := bucketPrefix_add_count_le_len bkt b
        omega
      have hu_s := read_f3_of_disjoint hst hfb1 hk hdisj_bi hdisj_bc hout (hf3 iF)
      have he_s : ItemBufValid e.buf.w totalBits cap e.buf s :=
        ⟨rfl, hfb1, hfbw, hst, hbd, hfit_tb, hsfr.symm ▸ hfr⟩
      have hce_s : BucketCntValid e.buf.w totalBits e.cnt s :=
        ⟨hcew, hcb1, hcbw, hfit_tb, hcbd, hsfr.symm ▸ hcfr⟩
      have hft := buildTgtPermStep_ft he_s hce_s hsb hwf hlo_len hk hpb1 hpbw htbd b hu_s
        (hsb ▸ hcnt b)
      refine ⟨⟨totalBits, cap, he_s, hce_s, hlo_len, hk, hpb1, hpbw, htbd, by
        dsimp only
        rw [hu_s, Nat.add_sub_cancel_left, hsb, hcnt b]
        exact ⟨Nat.le_add_right _ _, b.isLt, by omega⟩⟩, ?_⟩
      framed_triple
      refine ⟨rfl, hsfr, (hwf.writeBitsAt hpbw _).writeBitsAt hcbw _, fun j hj => ?_, fun c => ?_,
        fun off width ht_d hc_d => ?_⟩
      · exact writeTgtCnt_tgt_eq (cLen := e.cnt.numBuckets) hw
          (fun j' => by rcases hdisj_tc with h | h <;> [left; right] <;> stride_omega)
          (lt_of_lt_of_le hpos_lt hlen_p) (by stride_omega) htg j hj hk rfl
      · exact writeTgtCnt_cnt_eq bkt hk hw (lt_of_le_of_lt hpos_lt hlen_c) (by stride_omega)
          hdisj_tc hcnt rfl c
      · exact (writeTgtCnt_disjoint hw (by stride_omega) (by stride_omega) ht_d hc_d).trans
          (hout off width ht_d hc_d))
    fun _ _ ⟨_, hsfr, hwf, htg, _, hout⟩ _ =>
      ⟨hsfr, hwf, fun i => htg i i.isLt, hout⟩

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witness -/

private example :
    let buf : ItemBufEnv := ⟨16, 0, 0, 2, 13⟩
    let cnt : BucketCntEnv := ⟨16, 0, 40, 4, 2⟩
    let e : BuildTgtEnv := ⟨buf, cnt, 0, 3, 1, 48, 2⟩
    let bkt : Fin 3 → Fin 2 := fun i => if i.val = 1 then 0 else 1
    let s₀ : Memory.State :=
      ⟨fun a => if a = 0 then 128 else if a = 1 then 8 else if a = 2 then 4098 else 0, 8⟩
    let s₁ := (Memory.spec 0).clientState s₀ (buildTgtPermLoopProg ((e, 0), e.len))
    ItemBufValid 16 64 3 buf s₀ ∧
    BucketCntValid 16 64 cnt s₀ ∧
    BuildTgtPermLoopPre 16 ((e, 0), e.len) s₀ ∧
    (∀ i : Fin 3, readBitsAt 0 (48 + i.val * 2) 2 16 s₁.mem = (bucketRankPerm bkt i).val) := by
  intro buf cnt e bkt s₀ s₁
  have hwf₀ : Memory.WellFormed 16 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀]
    split_ifs <;> decide⟩
  have hbu : ItemBufValid 16 64 3 buf s₀ :=
    ⟨rfl, by decide, by decide, rfl, by decide, by decide, by decide⟩
  have hce : BucketCntValid 16 64 cnt s₀ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
  have hf3 : ∀ i : Fin 3, readBitsAt buf.streamBase
      (itemSlotBitOff buf (e.lo + i.val) + 3 * buf.fieldBits) buf.fieldBits 16 s₀.mem =
      e.baseChild + (bkt i).val := by
    intro i
    fin_cases i <;> decide
  have hpref₀ : ∀ b : Fin 2, readBitsAt cnt.streamBase
      (cnt.cntBitOff + b.val * cnt.cntBits) cnt.cntBits 16 s₀.mem = bucketPrefix bkt b := by
    intro b
    fin_cases b <;> decide
  obtain ⟨hpre, hft⟩ := buildTgtPermLoop_spec (e := e) hbu hce hwf₀ rfl (by decide) (by decide)
    (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide))
    (by decide) (by decide) bkt hf3 hpref₀
  obtain ⟨_, s', -, hs', -, -, -, -, htg, -⟩ := hft.exists_eq
  refine ⟨hbu, hce, hpre, fun i => ?_⟩
  simpa only [s₁, hs'] using htg i

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

end
