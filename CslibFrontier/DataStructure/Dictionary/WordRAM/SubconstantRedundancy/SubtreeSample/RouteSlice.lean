/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.BucketRank
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ItemBuf
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.BuildTgt
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Inner-Node Child Routing and In-Place Slice Grouping (`routeNodeSliceGenProg`)

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5.5, Algorithm 4](https://arxiv.org/html/2310.20536v1#S5)).
Provides this formalization's parameter-free (`¬ReadsWidth`, `work = 0`, `O(memoryCost + 1)`
native instructions) in-place item-buffer routing pass for a single inner node `u` at level
`1 ≤ ℓ < P.depth`:

1. **Counter initialization (`zeroBucketLoopProg`)**: zeros the `2 ^ branchBits` bucket counters in
   `e.route.cnt`.
2. **Item routing & bucket counting**: traverses `[e.route.lo, e.route.lo + e.route.len)`,
   evaluating `idCompressorGenProg` and `routerRoundGenProg` to compute child offset `b`, updating
   record fields `(f0, f1, f2, f3) := (xL', xR', qCur, baseChild + b)` while leaving `(f4, f5)`
   unchanged, and incrementing `cnt[b]`.
3. **Exclusive prefix sum (`prefixSumLoopProg`)**: converts bucket counts into exclusive offsets.
4. **Target permutation & in-place reorder (`buildTgtPermLoopProg`, `cyclePermItemsGenProg`)**:
   writes `tgt[i] := (bucketRankPerm bkt i).val` and permutes the item slice in place so each
   child `b` occupies `[lo + bucketPrefix bkt b, lo + bucketPrefix bkt b + bucketCount bkt b)`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.RouteItemsEnv`,
  `encRouteItemsEnv`: `47`-word parameter record for inner-node item routing and `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.RouteNodeSliceEnv`,
  `encRouteNodeSliceEnv`: `49`-word full single-node routing bundle and `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.RouteNodeSlicePre`,
  `routeNodeSliceGenProg`: safety domain and parameter-free inner-node slice-routing program.

## Main results

* `realizes_routeNodeSliceGen`: parameter-free `Realizes .exact` (`work = 0`) certificate for
  `routeNodeSliceGenProg`.
* `routeNodeSlice_spec`: `Memory.FramedTriple` functional, `SeedEvalReady`-preserving, and
  bitstream-preserving specification for `routeNodeSliceGenProg e` (`cost ≤ 10 * numBuckets +`
  `len * (idCompressorCostBound + routerRoundCostBound + 176)`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.Probability

/-! ## Section 1: Environments, Step Program, and `Realizes` Certificates -/

/-- Runtime parameter record for routing items in `[lo, lo + len)` of an inner node at level
`1 ≤ ℓ < depth` and accumulating packed child bucket counts in `cnt`. -/
structure RouteItemsEnv where
  /-- Packed item buffer descriptor (`w`, `streamBase`, `itemsBitOff`, `fieldBits`, `stride`). -/
  buf : ItemBufEnv
  /-- Packed bucket-count array descriptor (`w`, `streamBase`, `cntBitOff`, `cntBits`,
  `numBuckets`). -/
  cnt : BucketCntEnv
  /-- Starting record index of the slice `[lo, lo + len)`. -/
  lo : ℕ
  /-- Number of records in the slice `[lo, lo + len)`. -/
  len : ℕ
  /-- Level-`1` flag (`1` when `ℓ = 1`, `0` otherwise). -/
  isLvlOne : ℕ
  /-- Parent quotient remainder bit width (`P.remBits (ℓ - 1)` when `ℓ > 1`). -/
  remPrev : ℕ
  /-- First child node index `curNode * 2 ^ P.branchBits ℓ` at level `ℓ + 1`. -/
  baseChild : ℕ
  /-- Child branching bit width `P.branchBits ℓ`. -/
  branchBits : ℕ
  /-- Bitmask `2 ^ branchBits - 1` extracting the low branching bits from `idVal`. -/
  maskBranch : ℕ
  /-- Next-level key-ID bit width `P.idBits (ℓ + 1)`. -/
  idBitsSucc : ℕ
  /-- Bitmask `2 ^ idBitsSucc - 1` extracting `xL'` from `idVal >>> branchBits`. -/
  maskIdSucc : ℕ
  /-- Trinomial ID-compressor parameters for level `ℓ`. -/
  tp : TrinomialEvalParams
  /-- Child-router evaluation parameters for level `ℓ`. -/
  rp : RouterEvalParams
  deriving DecidableEq

/-- Faithful `47`-word register encoding of `RouteItemsEnv`. -/
word_enc_structure encRouteItemsEnv : RouteItemsEnv where
  buf : encItemBufEnv,
  cnt : encBucketCntEnv,
  lo : wordWords,
  len : wordWords,
  isLvlOne : wordWords,
  remPrev : wordWords,
  baseChild : wordWords,
  branchBits : wordWords,
  maskBranch : wordWords,
  idBitsSucc : wordWords,
  maskIdSucc : wordWords,
  tp : encTrinomialEvalParams,
  rp : encRouterEvalParams

instance : WordEncoding RouteItemsEnv := ⟨47, encRouteItemsEnv⟩

private def writeItem4GenProg : (ItemBufEnv × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog Unit
  | ((e, idx), ((v0, v1), (v2, v3))) => do
    let b := itemSlotBitOff e idx
    writeBitsAtGenProg (⟨e.streamBase, b, e.fieldBits, e.w⟩, v0)
    writeBitsAtGenProg (⟨e.streamBase, b + e.fieldBits, e.fieldBits, e.w⟩, v1)
    writeBitsAtGenProg (⟨e.streamBase, b + 2 * e.fieldBits, e.fieldBits, e.w⟩, v2)
    writeBitsAtGenProg (⟨e.streamBase, b + 3 * e.fieldBits, e.fieldBits, e.w⟩, v3)

private theorem readItemTuplePre_slot_bounds {w idx : ℕ} {e : ItemBufEnv} {s : Memory.State}
    (hpre : ReadItemTuplePre w (e, idx) s) :
    ∃ totalBits, e.w = w ∧ 0 < w ∧ e.fieldBits ≤ w ∧
      itemSlotBitOff e idx + 3 * e.fieldBits < totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      Fits w (itemSlotBitOff e idx + 3 * e.fieldBits) ∧ Fits w 3 := by
  obtain ⟨totalBits, hew, hfb1, hfbw, hst, hbd, hfit, hfr⟩ := hpre
  dsimp only [itemSlotBitOff]
  exact ⟨totalBits, hew, by omega, hfbw, by stride_omega, hfr, by fits, by fits⟩

private theorem realizes_writeItem4Gen :
    Realizes .exact writeItem4GenProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, idx), _) s => ReadItemTuplePre w (e, idx) s) (fun _ _ => 0) := by
  unfold writeItem4GenProg
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨⟨e, idx⟩, ⟨⟨v0, v1⟩, ⟨v2, v3⟩⟩⟩
    obtain ⟨totalBits, hew, hw, hfbw, hbd, hfr, hfit, hfit3⟩ :=
      readItemTuplePre_slot_bounds h
    dsimp only [itemSlotBitOff] at *
    repeat rw [clientState_writeBitsAtGenProg]
    first
      | exact hfit
      | wram_omega
      | exact ⟨totalBits, hew, hw, hfbw, by
          dsimp only
          omega, hfr⟩

private def routeItemStepProg : RouteItemsEnv × ℕ → Memory.Prog ℕ
  | (e, i) => do
    let tup ← readItemTupleGenProg (e.buf, e.lo + i)
    let (idVal, _) ← idCompressorGenProg (e.tp, (tup.f0, tup.f1))
    let qCur ← if e.isLvlOne = 1 then pure tup.f1 else pure ((tup.f2 <<< e.remPrev) + tup.f1)
    let loB := idVal &&& e.maskBranch
    let hiB := idVal >>> e.branchBits
    let r ← routerRoundGenProg (e.rp, hiB)
    let b := loB ^^^ r
    let xLNext := hiB &&& e.maskIdSucc
    let xRNext := hiB >>> e.idBitsSucc
    writeItem4GenProg ((e.buf, e.lo + i), ((xLNext, xRNext), (qCur, e.baseChild + b)))
    let cOff := e.cnt.cntBitOff + b * e.cnt.cntBits
    let cur ← readBitsAtGenProg ⟨e.cnt.streamBase, cOff, e.cnt.cntBits, e.cnt.w⟩
    writeBitsAtGenProg (⟨e.cnt.streamBase, cOff, e.cnt.cntBits, e.cnt.w⟩, cur + 1)
    pure (i + 1)

private def RouteItemStepPre (w : ℕ) : RouteItemsEnv × ℕ → Memory.State → Prop
  | (e, i), s =>
    ∃ totalBits cap,
      ItemBufValid w totalBits cap e.buf s ∧
      BucketCntValid w totalBits e.cnt s ∧
      e.cnt.streamBase = e.buf.streamBase ∧
      e.lo + e.len ≤ cap ∧ i < e.len ∧
      e.remPrev < w ∧ e.branchBits < w ∧ e.maskBranch = 2 ^ e.branchBits - 1 ∧
      e.cnt.numBuckets = 2 ^ e.branchBits ∧
      e.idBitsSucc < w ∧ e.maskIdSucc = 2 ^ e.idBitsSucc - 1 ∧
      (let tup := readItemTuple e.buf s.mem (e.lo + i)
       IdCompressorPre w (e.tp, (tup.f0, tup.f1)) s ∧
       (let idVal :=
          ((Memory.spec 0).clientResult s (idCompressorGenProg (e.tp, (tup.f0, tup.f1)))).1
        let s₁ := (Memory.spec 0).clientState s (idCompressorGenProg (e.tp, (tup.f0, tup.f1)))
        idVal < 2 ^ w ∧ s₁.frontier = s.frontier ∧
        (e.isLvlOne = 1 ∨ (tup.f2 <<< e.remPrev) + tup.f1 < 2 ^ e.buf.fieldBits) ∧
        RouterRoundPre w (e.rp, idVal >>> e.branchBits) s₁ ∧
        (let r := (Memory.spec 0).clientResult s₁
            (routerRoundGenProg (e.rp, idVal >>> e.branchBits))
         let s₂ := (Memory.spec 0).clientState s₁
            (routerRoundGenProg (e.rp, idVal >>> e.branchBits))
         let b := (idVal &&& e.maskBranch) ^^^ r
         let qCur := if e.isLvlOne = 1 then tup.f1 else (tup.f2 <<< e.remPrev) + tup.f1
         let s₃ := (Memory.spec 0).clientState s₂
           (writeItem4GenProg ((e.buf, e.lo + i),
             (((idVal >>> e.branchBits) &&& e.maskIdSucc,
               (idVal >>> e.branchBits) >>> e.idBitsSucc), (qCur, e.baseChild + b))))
         r < 2 ^ e.branchBits ∧ s₂.frontier = s.frontier ∧ s₃.frontier = s.frontier ∧
         e.baseChild + b < 2 ^ e.buf.fieldBits ∧
         readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits)
           e.cnt.cntBits w s₃.mem + 1 < 2 ^ e.cnt.cntBits)))

private theorem routeItemStep_fit_bounds {w totalBits cap i idVal r : ℕ}
    {e : RouteItemsEnv} {s : Memory.State}
    (he : ItemBufValid w totalBits cap e.buf s) (hce : BucketCntValid w totalBits e.cnt s)
    (hlo : e.lo + e.len ≤ cap) (hi : i < e.len)
    (hbb : e.branchBits < w) (hmb : e.maskBranch = 2 ^ e.branchBits - 1)
    (hnb : e.cnt.numBuckets = 2 ^ e.branchBits)
    (hids : e.idBitsSucc < w) (hmids : e.maskIdSucc = 2 ^ e.idBitsSucc - 1)
    (hid_w : idVal < 2 ^ w) (hr_lt : r < 2 ^ e.branchBits) :
    let b := (idVal &&& e.maskBranch) ^^^ r
    Fits w (e.lo + i) ∧ Fits w (i + 1) ∧ Fits w 1 ∧
    Fits w (idVal &&& e.maskBranch) ∧ Fits w (idVal >>> e.branchBits) ∧
    Fits w b ∧ Fits w ((idVal >>> e.branchBits) &&& e.maskIdSucc) ∧
    Fits w ((idVal >>> e.branchBits) >>> e.idBitsSucc) ∧
    e.cnt.cntBitOff + b * e.cnt.cntBits < totalBits ∧
    Fits w (e.cnt.cntBitOff + b * e.cnt.cntBits) ∧ Fits w (b * e.cnt.cntBits) := by
  obtain ⟨_, hfb1, _, hst, hbd, hfit_tb, _⟩ := he
  obtain ⟨_, _, _, _, hcbd, _⟩ := hce
  have hlo_bd : e.lo + i + 1 ≤ cap * e.buf.stride := by stride_omega
  have hi_bd : i + 1 ≤ cap * e.buf.stride := by stride_omega
  have hbb_w : 2 ^ e.branchBits < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two hbb
  have hids_w : 2 ^ e.idBitsSucc < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two hids
  have hlo_lt : idVal &&& e.maskBranch < 2 ^ e.branchBits := by
    rw [hmb, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb_lt : (idVal &&& e.maskBranch) ^^^ r < 2 ^ e.branchBits := Nat.xor_lt_two_pow hlo_lt hr_lt
  have hdiv_lt : idVal >>> e.branchBits < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt hid_w
  have hxl_lt : (idVal >>> e.branchBits) &&& e.maskIdSucc < 2 ^ e.idBitsSucc := by
    rw [hmids, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hxr_lt : (idVal >>> e.branchBits) >>> e.idBitsSucc < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt hdiv_lt
  have hb_nb : (idVal &&& e.maskBranch) ^^^ r < e.cnt.numBuckets := hnb.symm ▸ hb_lt
  have hm_b : (((idVal &&& e.maskBranch) ^^^ r) + 1) * e.cnt.cntBits ≤
      e.cnt.numBuckets * e.cnt.cntBits := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb_nb)
  have hc_lt : e.cnt.cntBitOff + ((idVal &&& e.maskBranch) ^^^ r) * e.cnt.cntBits < totalBits := by
    stride_omega
  exact ⟨by fits, by fits, by fits, hlo_lt.trans hbb_w, hdiv_lt, hb_lt.trans hbb_w,
    hxl_lt.trans hids_w, hxr_lt, hc_lt, by fits, by fits⟩

private theorem realizes_routeItemStep :
    Realizes .exact routeItemStepProg WordEncoding.encode WordEncoding.encode
      RouteItemStepPre (fun _ _ => 0) := by
  unfold routeItemStepProg
  realize [realizes_readItemTupleGen, realizes_idCompressorGen, realizes_routerRoundGen,
    realizes_writeItem4Gen, realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨e, i⟩
    dsimp only at *
    obtain ⟨totalBits, cap, he, hce, _, hlo_len, hi_lt, hrem_w, hbb_w, hmb_eq, hnb_eq,
      hids_w, hmids_eq, hid_pre, hid_w, hfr1, hq_case, hrr_pre, hr_lt, hfr2, hfr3,
      huc_lt, hcnt_lt⟩ := h
    have ⟨hew, hfb1, hfbw, hst, hbd, hfit_tb, hfr⟩ := he
    have ⟨hcew, _, hcbw, _, _, hcfr⟩ := hce
    have hw : 0 < w := by omega
    have hbd_i : e.buf.itemsBitOff + (e.lo + i + 1) * e.buf.stride ≤ totalBits := by stride_omega
    obtain ⟨tup, t_rd, hres_rd, hst_rd, -, -, htup_eq, ht_eq⟩ :=
      (readItemTupleGenProg_framedTriple hew hw hst hbd_i hfr).exists_eq
    have hres_rt : (Memory.spec 0).clientResult s (readItemTupleGenProg (e.buf, e.lo + i)) =
        readItemTuple e.buf s.mem (e.lo + i) := hres_rd.trans htup_eq
    have hst_rt : (Memory.spec 0).clientState s (readItemTupleGenProg (e.buf, e.lo + i)) = s :=
      hst_rd.trans ht_eq
    rw [hres_rt, hst_rt] at *
    have hpow_f : 2 ^ e.buf.fieldBits ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hfbw
    have hpow_c : 2 ^ e.cnt.cntBits ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hcbw
    have hfb := routeItemStep_fit_bounds he hce hlo_len hi_lt hbb_w hmb_eq hnb_eq hids_w hmids_eq
      hid_w hr_lt
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    first
      | exact hfb.1 | exact hfb.2.1 | exact hfb.2.2.1
      | exact hfb.2.2.2.2.2.1 | exact hfb.2.2.2.2.2.2.2.2.2.1
      | exact ⟨totalBits, hew, hfb1, hfbw, hst, hbd_i, hfit_tb, hfr⟩
      | exact ⟨totalBits, hew, hfb1, hfbw, hst, hbd_i, hfit_tb, hfr2.symm ▸ hfr⟩
      | exact hid_pre | exact hrr_pre
      | exact huc_lt.trans_le hpow_f
      | (have h1 : e.isLvlOne = 1 := by assumption
         rw [ite_eq_left h1] at hfr3 hcnt_lt
         first
           | exact ⟨totalBits, hcew, hw, hcbw, hfb.2.2.2.2.2.2.2.2.1, hfr3.symm ▸ hcfr⟩
           | (rw [hcew]
              exact hcnt_lt.trans_le hpow_c))
      | (have hno : ¬ e.isLvlOne = 1 := by assumption
         rw [ite_eq_right hno] at hfr3 hcnt_lt
         first
           | exact ⟨totalBits, hcew, hw, hcbw, hfb.2.2.2.2.2.2.2.2.1, hfr3.symm ▸ hcfr⟩
           | (rw [hcew]
              exact hcnt_lt.trans_le hpow_c)
           | exact (hq_case.resolve_left hno).trans_le hpow_f)

private def routeItemsLoopProg : (RouteItemsEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, i), fuel) => iterate routeItemStepProg e fuel i

private theorem realizes_routeItemsLoop :
    Realizes .exact routeItemsLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, i), fuel) s => iterationSafe routeItemStepProg RouteItemStepPre w e fuel i s)
      (fun _ _ => 0) := by
  unfold routeItemsLoopProg
  exact Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_routeItemStep
    fun ⟨_, _⟩ _ => by
      dsimp only [routeItemStepProg, readItemTupleGenProg, writeItem4GenProg]
      prog_cost [memoryCost_readBitsAtGenProg, memoryCost_writeBitsAtGenProg]

/-- Full single-node inner-slice routing bundle combining item routing (`route`) with the
scratch target permutation array `[tgtBitOff, tgtBitOff + route.len * ptrBits)`. -/
structure RouteNodeSliceEnv where
  /-- Item-routing and bucket-counting parameters for the inner node's slice. -/
  route : RouteItemsEnv
  /-- Bit offset of the temporary target-permutation array `tgt`. -/
  tgtBitOff : ℕ
  /-- Bit width of each target index in `tgt` (`1 ≤ ptrBits ≤ w`). -/
  ptrBits : ℕ
  deriving DecidableEq

/-- Faithful `49`-word register encoding of `RouteNodeSliceEnv`. -/
word_enc_structure encRouteNodeSliceEnv : RouteNodeSliceEnv where
  route : encRouteItemsEnv,
  tgtBitOff : wordWords,
  ptrBits : wordWords

instance : WordEncoding RouteNodeSliceEnv := ⟨49, encRouteNodeSliceEnv⟩

/-- Complete parameter-free in-place child-routing and slice-grouping program for an inner node
at level `1 ≤ ℓ < depth` on `[e.route.lo, e.route.lo + e.route.len)`. -/
@[irreducible] def routeNodeSliceGenProg : RouteNodeSliceEnv → Memory.Prog Unit
  | e => do
    let _ ← zeroBucketLoopProg ((e.route.cnt, 0), e.route.cnt.numBuckets)
    let _ ← routeItemsLoopProg ((e.route, 0), e.route.len)
    let _ ← prefixSumLoopProg ((e.route.cnt, (0, 0)), e.route.cnt.numBuckets)
    let bt : BuildTgtEnv :=
      { buf := e.route.buf
        cnt := e.route.cnt
        lo := e.route.lo
        len := e.route.len
        baseChild := e.route.baseChild
        tgtBitOff := e.tgtBitOff
        ptrBits := e.ptrBits }
    let _ ← buildTgtPermLoopProg ((bt, 0), e.route.len)
    let cp : CyclePermEnv :=
      { buf := e.route.buf
        lo := e.route.lo
        len := e.route.len
        tgtBitOff := e.tgtBitOff
        ptrBits := e.ptrBits }
    cyclePermItemsGenProg cp

/-- Safety domain for `routeNodeSliceGenProg`; discharged via `routeNodeSlice_spec`. -/
def RouteNodeSlicePre (w : ℕ) : RouteNodeSliceEnv → Memory.State → Prop
  | e, s₀ =>
    let s₁ := (Memory.spec 0).clientState s₀
      (zeroBucketLoopProg ((e.route.cnt, 0), e.route.cnt.numBuckets))
    let s₂ := (Memory.spec 0).clientState s₁ (routeItemsLoopProg ((e.route, 0), e.route.len))
    let s₃ := (Memory.spec 0).clientState s₂
      (prefixSumLoopProg ((e.route.cnt, (0, 0)), e.route.cnt.numBuckets))
    let bt : BuildTgtEnv :=
      { buf := e.route.buf, cnt := e.route.cnt, lo := e.route.lo, len := e.route.len,
        baseChild := e.route.baseChild, tgtBitOff := e.tgtBitOff, ptrBits := e.ptrBits }
    let s₄ := (Memory.spec 0).clientState s₃ (buildTgtPermLoopProg ((bt, 0), e.route.len))
    let cp : CyclePermEnv :=
      { buf := e.route.buf, lo := e.route.lo, len := e.route.len,
        tgtBitOff := e.tgtBitOff, ptrBits := e.ptrBits }
    ZeroBucketLoopPre w ((e.route.cnt, 0), e.route.cnt.numBuckets) s₀ ∧
    iterationSafe routeItemStepProg RouteItemStepPre w e.route e.route.len 0 s₁ ∧
    PrefixSumLoopPre w ((e.route.cnt, (0, 0)), e.route.cnt.numBuckets) s₂ ∧
    BuildTgtPermLoopPre w ((bt, 0), e.route.len) s₃ ∧
    CyclePermItemsPre w cp s₄

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`routeNodeSliceGenProg`. -/
theorem realizes_routeNodeSliceGen :
    Realizes .exact routeNodeSliceGenProg WordEncoding.encode WordEncoding.encode
      RouteNodeSlicePre (fun _ _ => 0) := by
  unfold routeNodeSliceGenProg
  realize [realizes_zeroBucketLoop, realizes_routeItemsLoop, realizes_prefixSumLoop,
    realizes_buildTgtPermLoop, realizes_cyclePermItemsGen]
  all_goals
    dsimp only [RouteNodeSlicePre] at h ⊢
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    first
      | exact h0
      | exact h1
      | exact h2
      | exact h3
      | exact h4

/-! ## Section 2: Step and Loop Functional Specifications -/

private theorem writeItem4_mem_disj {w idx v0 v1 v2 v3 : ℕ} {e : ItemBufEnv}
    {mem : ℕ → ℕ} (hw : 0 < w) :
    let b := itemSlotBitOff e idx
    let m0 := writeBitsAt e.streamBase b e.fieldBits w mem v0
    let m1 := writeBitsAt e.streamBase (b + e.fieldBits) e.fieldBits w m0 v1
    let m2 := writeBitsAt e.streamBase (b + 2 * e.fieldBits) e.fieldBits w m1 v2
    let m3 := writeBitsAt e.streamBase (b + 3 * e.fieldBits) e.fieldBits w m2 v3
    ∀ off width,
      (off + width ≤ b ∨ b + 4 * e.fieldBits ≤ off) →
      readBitsAt e.streamBase off width w m3 = readBitsAt e.streamBase off width w mem := by
  intro b m0 m1 m2 m3 off width hd
  have disj : ∀ k ≤ 3,
      b + k * e.fieldBits + e.fieldBits ≤ off ∨ off + width ≤ b + k * e.fieldBits := fun k hk =>
    hd.elim (fun h => Or.inr (by stride_omega)) (fun h => Or.inl (by stride_omega))
  rw [readBitsAt_writeBitsAt_of_disjoint hw (disj 3 (by decide)),
    readBitsAt_writeBitsAt_of_disjoint hw (disj 2 (by decide)),
    readBitsAt_writeBitsAt_of_disjoint hw
      (by simpa only [Nat.one_mul] using disj 1 (by decide)),
    readBitsAt_writeBitsAt_of_disjoint hw
      (by simpa only [Nat.zero_mul, Nat.add_zero] using disj 0 (by decide))]

private theorem writeItem4_mem_tuple {w idx v0 v1 v2 v3 : ℕ} {e : ItemBufEnv}
    {mem : ℕ → ℕ} (hew : e.w = w) (hw : 0 < w)
    (hv0 : v0 < 2 ^ e.fieldBits) (hv1 : v1 < 2 ^ e.fieldBits)
    (hv2 : v2 < 2 ^ e.fieldBits) (hv3 : v3 < 2 ^ e.fieldBits) :
    let b := itemSlotBitOff e idx
    let m0 := writeBitsAt e.streamBase b e.fieldBits w mem v0
    let m1 := writeBitsAt e.streamBase (b + e.fieldBits) e.fieldBits w m0 v1
    let m2 := writeBitsAt e.streamBase (b + 2 * e.fieldBits) e.fieldBits w m1 v2
    let m3 := writeBitsAt e.streamBase (b + 3 * e.fieldBits) e.fieldBits w m2 v3
    readItemTuple e m3 idx =
      { readItemTuple e mem idx with f0 := v0, f1 := v1, f2 := v2, f3 := v3 } := by
  intro b m0 m1 m2 m3
  have hf0 : readBitsAt e.streamBase b e.fieldBits w m3 = v0 := by
    rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
      readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
      readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ hv0]
  have hf1 : readBitsAt e.streamBase (b + e.fieldBits) e.fieldBits w m3 = v1 := by
    rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
      readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ hv1]
  have hf2 : readBitsAt e.streamBase (b + 2 * e.fieldBits) e.fieldBits w m3 = v2 := by
    rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ hv2]
  have hf3 : readBitsAt e.streamBase (b + 3 * e.fieldBits) e.fieldBits w m3 = v3 :=
    readBitsAt_writeBitsAt_self _ _ _ _ _ hv3
  have hf4 : readBitsAt e.streamBase (b + 4 * e.fieldBits) e.fieldBits w m3 =
      readBitsAt e.streamBase (b + 4 * e.fieldBits) e.fieldBits w mem :=
    writeItem4_mem_disj hw (b + 4 * e.fieldBits) e.fieldBits (Or.inr le_rfl)
  have hf5 : readBitsAt e.streamBase (b + 5 * e.fieldBits) e.fieldBits w m3 =
      readBitsAt e.streamBase (b + 5 * e.fieldBits) e.fieldBits w mem :=
    writeItem4_mem_disj hw (b + 5 * e.fieldBits) e.fieldBits (Or.inr (by omega))
  dsimp only [b] at hf0 hf1 hf2 hf3 hf4 hf5
  dsimp only [readItemTuple]
  rw [hew, hf0, hf1, hf2, hf3, hf4, hf5]

private theorem writeItem4GenProg_framedTriple {w totalBits cap idx v0 v1 v2 v3 : ℕ}
    {e : ItemBufEnv} {s : Memory.State} (he : ItemBufValid w totalBits cap e s)
    (hwf : Memory.WellFormed w s) (hidx : idx < cap)
    (hv0 : v0 < 2 ^ e.fieldBits) (hv1 : v1 < 2 ^ e.fieldBits)
    (hv2 : v2 < 2 ^ e.fieldBits) (hv3 : v3 < 2 ^ e.fieldBits) :
    Memory.FramedTriple w s (writeItem4GenProg ((e, idx), ((v0, v1), (v2, v3)))) 16
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r s' =>
      r = () ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      readItemTuple e s'.mem idx =
        { readItemTuple e s.mem idx with f0 := v0, f1 := v1, f2 := v2, f3 := v3 } ∧
      ∀ off width,
        (off + width ≤ itemSlotBitOff e idx ∨ itemSlotBitOff e idx + 4 * e.fieldBits ≤ off) →
        readBitsAt e.streamBase off width w s'.mem = readBitsAt e.streamBase off width w s.mem := by
  obtain ⟨rfl, hfb1, hfbw, hst, hbd, _, hfr⟩ := he
  have hw : 0 < e.w := by omega
  have hpos : ∀ k ≤ 3, itemSlotBitOff e idx + k * e.fieldBits < totalBits := fun k hk => by
    dsimp only [itemSlotBitOff]
    stride_omega
  have hf0 := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := itemSlotBitOff e idx) (width := e.fieldBits) (val := v0)
    hfbw (by simpa only [Nat.zero_mul, Nat.add_zero] using hpos 0 (by decide)) hwf hfr
  have hwf1 := hwf.writeBitsAt (base := e.streamBase) (bitPos := itemSlotBitOff e idx) hfbw v0
  have hf1 := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := itemSlotBitOff e idx + e.fieldBits) (width := e.fieldBits)
    (val := v1) hfbw (by simpa only [Nat.one_mul] using hpos 1 (by decide)) hwf1 hfr
  have hwf2 := hwf1.writeBitsAt (base := e.streamBase)
    (bitPos := itemSlotBitOff e idx + e.fieldBits) hfbw v1
  have hf2 := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := itemSlotBitOff e idx + 2 * e.fieldBits) (width := e.fieldBits)
    (val := v2) hfbw (hpos 2 (by decide)) hwf2 hfr
  have hwf3 := hwf2.writeBitsAt (base := e.streamBase)
    (bitPos := itemSlotBitOff e idx + 2 * e.fieldBits) hfbw v2
  have hf3 := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := itemSlotBitOff e idx + 3 * e.fieldBits) (width := e.fieldBits)
    (val := v3) hfbw (hpos 3 (by decide)) hwf3 hfr
  unfold writeItem4GenProg
  dsimp only
  framed_triple
  exact ⟨rfl, rfl, hwf3.writeBitsAt hfbw v3, writeItem4_mem_tuple rfl hw hv0 hv1 hv2 hv3,
    writeItem4_mem_disj hw⟩

private theorem routeSeeds_eq_of_disj {P : TreeSchedule}
    {w totalBits streamBase clmulBase scratchBase n_clmul nodeBitOff ℓ : ℕ}
    {s : Memory.State} {mem' : ℕ → ℕ}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ < P.depth)
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (hbit : ∀ pos, nodeBitOff ≤ pos → pos < nodeBitOff + P.nodeHashSeedBits ℓ →
      readBitsAt streamBase pos 1 w mem' = readBitsAt streamBase pos 1 w s.mem) :
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)
    extractIdSeed P ℓ streamBase nodeBitOff n_clmul w mem' =
      extractIdSeed P ℓ streamBase nodeBitOff n_clmul w s.mem ∧
    extractRouterSeed P ℓ streamBase (nodeBitOff + idB) n_clmul w mem' =
      extractRouterSeed P ℓ streamBase (nodeBitOff + idB) n_clmul w s.mem := by
  intro idB
  have hcl_id : effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ w :=
    (effChunkBits_le_clmulChunkBits _ _).trans (Nat.le_of_lt_succ (by
      have := hr.h2bTri_lt
      omega))
  have hns := nodeHashSeedBits_succ_lt_eq P (j := ℓ - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at hns
  refine ⟨?_, ?_⟩
  · rw [extractIdSeed_eq_equiv P hcl_id mem', extractIdSeed_eq_equiv P hcl_id s.mem]
    congr 1
    funext j
    exact Fin.ext (hbit _ (Nat.le_add_right _ _) (by omega))
  · refine extractRouterSeed_congr_bits P
      (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans (Nat.le_of_lt_succ (by
        have := hr.h2bTri_lt
        omega)))
      (fun hdt => ⟨(hr.dt_charBits_lt_w (by omega : nodeBitOff + idB + P.routerSeedBits ℓ ≤
        totalBits) hdt).le, (hr.branchBits_lt hℓ).le⟩)
      fun pos hp1 hp2 => hbit pos (by omega) (by omega)

private theorem routeSlice_disj_interval {lo len a b off width : ℕ} {e : ItemBufEnv}
    (hst : e.stride = 6 * e.fieldBits + 1)
    (hdisj_ab : itemSlotBitOff e (lo + len) ≤ a ∨ b ≤ itemSlotBitOff e lo)
    {i : ℕ} (hi : i < len)
    (h1 : itemSlotBitOff e (lo + i) ≤ off) (h2 : off + width ≤ itemDoneBitOff e (lo + i)) :
    off + width ≤ a ∨ b ≤ off := by
  dsimp only [itemSlotBitOff, itemDoneBitOff] at hdisj_ab h1 h2
  rcases hdisj_ab with ha | hb
  · exact Or.inl (by stride_omega)
  · exact Or.inr (by stride_omega)

private theorem readItemTuple_eq_of_region_disj {w lo len a b : ℕ} {e : ItemBufEnv}
    {mem mem' : ℕ → ℕ} (hew : e.w = w) (hst : e.stride = 6 * e.fieldBits + 1)
    (hdisj_ab : itemSlotBitOff e (lo + len) ≤ a ∨ b ≤ itemSlotBitOff e lo)
    (hbits : ∀ off width, (off + width ≤ a ∨ b ≤ off) →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w mem)
    (i : Fin len) :
    readItemTuple e mem' (lo + i.val) = readItemTuple e mem (lo + i.val) :=
  readItemTuple_congr fun off width h1 h2 =>
    hew ▸ hbits off width (routeSlice_disj_interval hst hdisj_ab i.isLt h1 h2)

private theorem readItemTuple_eq_of_two_regions_disj {w lo len a₁ b₁ a₂ b₂ : ℕ} {e : ItemBufEnv}
    {mem mem' : ℕ → ℕ} (hew : e.w = w) (hst : e.stride = 6 * e.fieldBits + 1)
    (hdisj1 : itemSlotBitOff e (lo + len) ≤ a₁ ∨ b₁ ≤ itemSlotBitOff e lo)
    (hdisj2 : itemSlotBitOff e (lo + len) ≤ a₂ ∨ b₂ ≤ itemSlotBitOff e lo)
    (hbits : ∀ off width, (off + width ≤ a₁ ∨ b₁ ≤ off) → (off + width ≤ a₂ ∨ b₂ ≤ off) →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w mem)
    (i : Fin len) :
    readItemTuple e mem' (lo + i.val) = readItemTuple e mem (lo + i.val) :=
  readItemTuple_congr fun off width h1 h2 => hew ▸ hbits off width
    (routeSlice_disj_interval hst hdisj1 i.isLt h1 h2)
    (routeSlice_disj_interval hst hdisj2 i.isLt h1 h2)

private theorem routeNodeSlice_post_rdy {P : TreeSchedule}
    {w totalBits streamBase clmulBase scratchBase n_clmul : ℕ} {S₁ S₂ S₃ : Set ℕ}
    {s₂ s₃ s₄ s₅ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₂)
    (hm3 : Memory.Modifies S₁ s₂ s₃) (hf3 : s₃.frontier = s₂.frontier)
    (hm4 : Memory.Modifies S₂ s₃ s₄) (hf4 : s₄.frontier = s₃.frontier)
    (hm5 : Memory.Modifies S₃ s₄ s₅) (hf5 : s₅.frontier = s₄.frontier)
    (hsub1 : Disjoint S₁ (Set.Ico clmulBase (clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (hsub2 : Disjoint S₂ (Set.Ico clmulBase (clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (hsub3 : Disjoint S₃ (Set.Ico clmulBase (clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w))) :
    SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₅ :=
  hr.congr_outside ((hf5.trans (hf4.trans hf3)) ▸ le_rfl) fun a h1 h2 => by
    have ha_lt : a < s₂.frontier := lt_of_lt_of_le (by omega) hr.hfr_cl
    rw [hm5.2 a (hf4 ▸ hf3 ▸ ha_lt) (Set.disjoint_right.mp hsub3 ⟨h1, h2⟩),
      hm4.2 a (hf3 ▸ ha_lt) (Set.disjoint_right.mp hsub2 ⟨h1, h2⟩),
      hm3.2 a ha_lt (Set.disjoint_right.mp hsub1 ⟨h1, h2⟩)]

private theorem readItemTuple_eq_of_step_disj {w lo i j : ℕ} {e : ItemBufEnv}
    {mem mem' : ℕ → ℕ} (hew : e.w = w) (hst : e.stride = 6 * e.fieldBits + 1) (hne : j ≠ i)
    (hdisj : ∀ off width,
      itemSlotBitOff e (lo + j) ≤ off → off + width ≤ itemDoneBitOff e (lo + j) →
      (off + width ≤ itemSlotBitOff e (lo + i) ∨
        itemSlotBitOff e (lo + i) + 4 * e.fieldBits ≤ off) →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w mem) :
    readItemTuple e mem' (lo + j) = readItemTuple e mem (lo + j) := by
  refine readItemTuple_congr fun off width h1 h2 => ?_
  rw [hew]
  refine hdisj off width h1 h2 ?_
  rcases itemSlot_disjoint_of_ne hst (show lo + j ≠ lo + i by omega) with hlt | hgt
  · dsimp only [itemDoneBitOff, itemSlotBitOff] at hlt h2 ⊢
    exact Or.inl (h2.trans (by omega))
  · dsimp only [itemDoneBitOff, itemSlotBitOff] at hgt h1 ⊢
    exact Or.inr (le_trans (by omega) h1)

private theorem routeStep_mem_disj {w totalBits i cOff val : ℕ} {e : RouteItemsEnv}
    {sMem rMem wMem : ℕ → ℕ} (hw : 0 < w) (hsb : e.cnt.streamBase = e.buf.streamBase)
    (hrr : ∀ a, e.buf.streamBase ≤ a → a < e.buf.streamBase + packedWords totalBits 1 w →
      rMem a = sMem a)
    (hw4 : ∀ off width,
      (off + width ≤ itemSlotBitOff e.buf (e.lo + i) ∨
        itemSlotBitOff e.buf (e.lo + i) + 4 * e.buf.fieldBits ≤ off) →
      readBitsAt e.buf.streamBase off width w wMem = readBitsAt e.buf.streamBase off width w rMem)
    {off width : ℕ} (htb : off < totalBits)
    (hsi : off + width ≤ itemSlotBitOff e.buf (e.lo + i) ∨
      itemSlotBitOff e.buf (e.lo + i) + 4 * e.buf.fieldBits ≤ off)
    (hcb : cOff + e.cnt.cntBits ≤ off ∨ off + width ≤ cOff) :
    readBitsAt e.buf.streamBase off width w
        (writeBitsAt e.cnt.streamBase cOff e.cnt.cntBits w wMem val) =
      readBitsAt e.buf.streamBase off width w sMem := by
  rw [hsb, readBitsAt_writeBitsAt_of_disjoint hw hcb, hw4 _ _ hsi]
  exact readBitsAt_congr hw htb hrr

private theorem routeStep_eval_bounds {P : TreeSchedule}
    {w totalBits cap clmulBase scratchBase n_clmul nodeBitOff ℓ i : ℕ}
    {e : RouteItemsEnv} {s s_id : Memory.State}
    (he : ItemBufValid w totalBits cap e.buf s) (hr : SeedEvalReady P w totalBits
      e.buf.streamBase clmulBase scratchBase n_clmul s)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ < P.depth)
    (hilo : e.isLvlOne = if ℓ = 1 then 1 else 0)
    (hbb_eq : e.branchBits = P.branchBits ℓ) (hmb_eq : e.maskBranch = 2 ^ e.branchBits - 1)
    (hnb_eq : e.cnt.numBuckets = 2 ^ e.branchBits) (hids_eq : e.idBitsSucc = P.idBits (ℓ + 1))
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (hb_fb : e.baseChild + 2 ^ P.branchBits ℓ ≤ 2 ^ e.buf.fieldBits)
    (hids_fb : P.idBits (ℓ + 1) ≤ e.buf.fieldBits) (hrem_fb : P.remBits ℓ ≤ e.buf.fieldBits)
    (hx_lt : let t := readItemTuple e.buf s.mem (e.lo + i)
      t.f0 < 2 ^ P.idBits ℓ ∧ t.f1 < P.idCompRightUniv ℓ ∧
      (ℓ = 1 ∨ t.f2 * 2 ^ e.remPrev + t.f1 < 2 ^ e.buf.fieldBits))
    (hid_mem : ∀ a, e.buf.streamBase ≤ a →
      a < e.buf.streamBase + packedWords totalBits 1 w → s_id.mem a = s.mem a) :
    let t := readItemTuple e.buf s.mem (e.lo + i)
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)
    let idVal := (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
      (extractIdSeed P ℓ e.buf.streamBase nodeBitOff n_clmul w s.mem)
      (⟨t.f0, hx_lt.1⟩, ⟨t.f1, hx_lt.2.1⟩)).val
    let hiB := idVal / 2 ^ P.branchBits ℓ
    let rS := extractRouterSeed P ℓ e.buf.streamBase (nodeBitOff + idB) n_clmul w s.mem
    (idB + P.routerSeedBits ℓ = P.nodeHashSeedBits ℓ) ∧
    idVal < 2 ^ w ∧
    (∃ _ : hiB < P.routerRightUniv ℓ, Fits w hiB) ∧
    extractRouterSeed P ℓ e.buf.streamBase (nodeBitOff + idB) n_clmul w s_id.mem = rS ∧
    hiB % 2 ^ P.idBits (ℓ + 1) < 2 ^ e.buf.fieldBits ∧
    hiB / 2 ^ P.idBits (ℓ + 1) < 2 ^ e.buf.fieldBits ∧
    (if e.isLvlOne = 1 then t.f1 else (t.f2 <<< e.remPrev) + t.f1) =
      (if ℓ = 1 then t.f1 else t.f2 * 2 ^ e.remPrev + t.f1) ∧
    (if ℓ = 1 then t.f1 else t.f2 * 2 ^ e.remPrev + t.f1) < 2 ^ e.buf.fieldBits ∧
    ∀ r : ℕ, r < 2 ^ P.branchBits ℓ →
      ((idVal &&& e.maskBranch) ^^^ r) < e.cnt.numBuckets ∧
      e.baseChild + ((idVal &&& e.maskBranch) ^^^ r) < 2 ^ e.buf.fieldBits := by
  intro t idB idVal hiB rS
  have hw : 0 < w := by
    have := he.2.1
    have := he.2.2.1
    omega
  have hns := nodeHashSeedBits_succ_lt_eq P (j := ℓ - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at hns
  have hid_lt : idVal < 2 ^ P.idBits ℓ := (FeistelPerm.idCompressorHead _ _ _ _).isLt
  have hid_w : idVal < 2 ^ w :=
    hid_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (hr.idBits_lt h1 hℓ.le))
  have hsL := P.idBits_step_le ℓ h1 hℓ
  have hru : P.routerRightUniv ℓ = 2 ^ (P.idBits ℓ - P.branchBits ℓ) := by
    dsimp only [TreeSchedule.routerRightUniv]
    rw [ite_eq_right (by omega)]
  have hhi : hiB < P.routerRightUniv ℓ := by
    rw [hru]
    exact Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, Nat.add_sub_of_le (by omega)])
  have hrem_e : P.idBits (ℓ + 1) + P.remBits ℓ = P.idBits ℓ - P.branchBits ℓ := by
    dsimp only [TreeSchedule.remBits]
    omega
  have hid_bd : idB + P.routerSeedBits ℓ = P.nodeHashSeedBits ℓ := by
    dsimp only [idB]
    omega
  refine ⟨hid_bd, hid_w, ⟨hhi, (Nat.div_le_self _ _).trans_lt hid_w⟩,
    extractRouterSeed_congr_bits P
      (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans (Nat.le_of_lt_succ (by
        have := hr.h2bTri_lt
        omega)))
      (fun hdt => ⟨(hr.dt_charBits_lt_w (by omega : nodeBitOff + idB + P.routerSeedBits ℓ ≤
        totalBits) hdt).le, (hr.branchBits_lt hℓ).le⟩)
      (fun pos hp1 hp2 => readBitsAt_congr hw (by omega) hid_mem),
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right Nat.two_pos hids_fb),
    (Nat.div_lt_of_lt_mul (show hiB < 2 ^ P.idBits (ℓ + 1) * 2 ^ P.remBits ℓ by
      rw [← Nat.pow_add, hrem_e, ← hru]
      exact hhi)).trans_le (Nat.pow_le_pow_right Nat.two_pos hrem_fb),
    (by
      rw [hilo, Nat.shiftLeft_eq]
      by_cases h11 : ℓ = 1
      · rw [ite_eq_left h11, ite_eq_left rfl, ite_eq_left h11]
      · rw [ite_eq_right h11, ite_eq_right (by decide), ite_eq_right h11]), ?_, fun r hr_lt => ?_⟩
  · by_cases h11 : ℓ = 1
    · rw [ite_eq_left h11]
      exact (readItemTuple_ltPow e.buf s.mem (e.lo + i)).2.1
    · rw [ite_eq_right h11]
      exact hx_lt.2.2.resolve_left h11
  · have hb_lt : (idVal &&& e.maskBranch) ^^^ r < 2 ^ P.branchBits ℓ := by
      rw [hmb_eq, hbb_eq, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) hr_lt
    exact ⟨hnb_eq.symm ▸ hbb_eq ▸ hb_lt, by omega⟩

private theorem routeStep_eval_ft {P : TreeSchedule}
    {w totalBits cap clmulBase scratchBase n_clmul nodeBitOff ℓ i : ℕ}
    {e : RouteItemsEnv} {s : Memory.State}
    (he : ItemBufValid w totalBits cap e.buf s) (hwf : Memory.WellFormed w s)
    (hr : SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ < P.depth)
    (hlo : e.lo + e.len ≤ cap) (hi : i < e.len)
    (hilo : e.isLvlOne = if ℓ = 1 then 1 else 0) (hrem_w : e.remPrev < w)
    (hbb_eq : e.branchBits = P.branchBits ℓ) (hmb_eq : e.maskBranch = 2 ^ e.branchBits - 1)
    (hnb_eq : e.cnt.numBuckets = 2 ^ e.branchBits) (hids_eq : e.idBitsSucc = P.idBits (ℓ + 1))
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (htp_eq : e.tp = mkIdTriParams P ℓ w e.buf.streamBase nodeBitOff clmulBase scratchBase n_clmul)
    (hrp_eq : e.rp = mkRouterEvalParams P ℓ w e.buf.streamBase
      (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
      clmulBase scratchBase n_clmul)
    (hb_fb : e.baseChild + 2 ^ P.branchBits ℓ ≤ 2 ^ e.buf.fieldBits)
    (hids_fb : P.idBits (ℓ + 1) ≤ e.buf.fieldBits) (hrem_fb : P.remBits ℓ ≤ e.buf.fieldBits)
    (hx_lt : let t := readItemTuple e.buf s.mem (e.lo + i)
      t.f0 < 2 ^ P.idBits ℓ ∧ t.f1 < P.idCompRightUniv ℓ ∧
      (ℓ = 1 ∨ t.f2 * 2 ^ e.remPrev + t.f1 < 2 ^ e.buf.fieldBits)) :
    let t := readItemTuple e.buf s.mem (e.lo + i)
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)
    let idVal := (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
      (extractIdSeed P ℓ e.buf.streamBase nodeBitOff n_clmul w s.mem)
      (⟨t.f0, hx_lt.1⟩, ⟨t.f1, hx_lt.2.1⟩)).val
    let hiB := idVal / 2 ^ P.branchBits ℓ
    let rS := extractRouterSeed P ℓ e.buf.streamBase (nodeBitOff + idB) n_clmul w s.mem
    let prog : Memory.Prog (ItemTuple × ℕ × ℕ) := do
      let tup ← readItemTupleGenProg (e.buf, e.lo + i)
      let (idVal', _) ← idCompressorGenProg (e.tp, (tup.f0, tup.f1))
      let r ← routerRoundGenProg (e.rp, idVal' >>> e.branchBits)
      pure (tup, idVal', r)
    ∃ (r : ℕ) (s_rt : Memory.State),
      IdCompressorPre w (e.tp, (t.f0, t.f1)) s ∧
      (let s₁ := (Memory.spec 0).clientState s (idCompressorGenProg (e.tp, (t.f0, t.f1)))
       ((Memory.spec 0).clientResult s (idCompressorGenProg (e.tp, (t.f0, t.f1)))).1 = idVal ∧
       s₁.frontier = s.frontier ∧
       RouterRoundPre w (e.rp, idVal >>> e.branchBits) s₁ ∧
       (Memory.spec 0).clientResult s₁ (routerRoundGenProg (e.rp, idVal >>> e.branchBits)) = r ∧
       (Memory.spec 0).clientState s₁ (routerRoundGenProg (e.rp, idVal >>> e.branchBits)) = s_rt) ∧
      r = (P.routerRound ℓ rS ⟨hiB, (routeStep_eval_bounds he hr h1 hℓ hilo hbb_eq hmb_eq
        hnb_eq hids_eq hseed_bd hb_fb hids_fb hrem_fb hx_lt fun _ _ _ => rfl).2.2.1.1⟩).val ∧
      r < 2 ^ P.branchBits ℓ ∧ s_rt.frontier = s.frontier ∧ Memory.WellFormed w s_rt ∧
      SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s_rt ∧
      (∀ a, e.buf.streamBase ≤ a → a < e.buf.streamBase + packedWords totalBits 1 w →
        s_rt.mem a = s.mem a) ∧
      Memory.FramedTriple w s prog
        (12 + idCompressorCostBound P ℓ n_clmul + routerRoundCostBound P ℓ n_clmul)
        (triScratchSet w e.tp ∪ routerScratchSet w e.rp) fun res s' =>
        res = (t, idVal, r) ∧ s' = s_rt := by
  intro t idB idVal hiB rS prog
  have ⟨hew, hfb1, hfbw, hst, hbd, hfit_tb, hfr⟩ := he
  have hw : 0 < w := by omega
  have hr_tup := readItemTupleGenProg_framedTriple (idx := e.lo + i) hew hw hst
    (by stride_omega) hfr
  have hxR_fit : Fits w t.f1 :=
    (readItemTuple_ltPow e.buf s.mem (e.lo + i)).2.1.trans_le
      (Nat.pow_le_pow_right Nat.two_pos hfbw)
  have hb_pre := routeStep_eval_bounds he hr h1 hℓ hilo hbb_eq hmb_eq hnb_eq hids_eq
    hseed_bd hb_fb hids_fb hrem_fb hx_lt (fun _ _ _ => rfl)
  have hns := hb_pre.1
  obtain ⟨hid_pre, hid_ft⟩ := idCompressorProg_spec (seedBitOff := nodeBitOff) hr hwf h1 hℓ.le
    (by omega) ⟨t.f0, hx_lt.1⟩ ⟨t.f1, hx_lt.2.1⟩ hxR_fit
  rw [← htp_eq] at hid_pre hid_ft
  obtain ⟨idPair, s_id, hid_res, hid_st, hid_eq, -, hid_out, hid_fr, hid_wf, hid_rdy,
    hid_mem, _⟩ := hid_ft.exists_eq
  have hid_val : idPair.1 = idVal := by
    rw [hid_out, FeistelPerm.idCompressorPerm_apply, FeistelPerm.feistelPair,
      ← FeistelPerm.idCompressorHead_apply]
  obtain ⟨hns', hid_w, ⟨hhi, hz_fit⟩, hrS_eq, -, -, -, -, _⟩ := routeStep_eval_bounds he hr h1 hℓ
    hilo hbb_eq hmb_eq hnb_eq hids_eq hseed_bd hb_fb hids_fb hrem_fb hx_lt hid_mem
  have hz_eq : idPair.1 >>> e.branchBits = hiB := by
    rw [hid_val, Nat.shiftRight_eq_div_pow, hbb_eq]
  obtain ⟨hrr_pre, hrr_ft⟩ := routerRoundProg_spec (seedBitOff := nodeBitOff + idB) hid_rdy hid_wf
    hℓ (by omega) ⟨hiB, hhi⟩ hz_fit
  rw [← hrp_eq] at hrr_pre hrr_ft
  obtain ⟨r_out, s_rt, hrr_res, hrr_st, hrr_eq, -, hrr_out, hrr_fr, hrr_wf, hrr_rdy,
    hrr_mem, _⟩ := hrr_ft.exists_eq
  have hr_eq : r_out = (P.routerRound ℓ rS ⟨hiB, hb_pre.2.2.1.1⟩).val :=
    hrr_out.trans (by rw [hrS_eq])
  have hrt_f := hr_tup.frame_mono (S' := triScratchSet w e.tp ∪ routerScratchSet w e.rp)
    (Set.empty_subset _)
  have hid_f := hid_eq.frame_mono (S' := triScratchSet w e.tp ∪ routerScratchSet w e.rp)
    Set.subset_union_left
  have hrr_f : Memory.FramedTriple w s_id (routerRoundGenProg (e.rp, idPair.1 >>> e.branchBits))
      (routerRoundCostBound P ℓ n_clmul) (routerScratchSet w e.rp)
      fun r' t' => r' = r_out ∧ t' = s_rt := by
    simpa only [hz_eq] using hrr_eq
  have hrr_fm := hrr_f.frame_mono (S' := triScratchSet w e.tp ∪ routerScratchSet w e.rp)
    Set.subset_union_right
  dsimp only at hid_res hid_st hid_f hrr_res hrr_st hrr_f hrr_fm
  refine ⟨r_out, s_rt, hid_pre,
    ⟨hid_res ▸ hid_val, hid_st.symm ▸ hid_fr, hid_st.symm ▸ (hid_val ▸ hz_eq) ▸ hrr_pre,
      hid_st.symm ▸ (hid_val ▸ hz_eq) ▸ hrr_res, hid_st.symm ▸ (hid_val ▸ hz_eq) ▸ hrr_st⟩,
    hr_eq, hr_eq ▸ (P.routerRound ℓ rS _).isLt, hrr_fr.trans hid_fr, hrr_wf, hrr_rdy,
    fun a h1' h2' => (hrr_mem a h1' h2').trans (hid_mem a h1' h2'), ?_⟩
  dsimp only [prog]
  refine Memory.FramedTriple.mono
    (c := 12 + (idCompressorCostBound P ℓ n_clmul + (routerRoundCostBound P ℓ n_clmul + 0)))
    ?_ (by omega) fun _ _ h => h
  exact hrt_f.call_eq Set.Subset.rfl (hid_f.call_eq Set.Subset.rfl
    (hrr_fm.call_eq Set.Subset.rfl (Memory.FramedTriple.pure ⟨by rw [hid_val], rfl⟩)))

private theorem routeStep_item_disj_cnt {k b off width : ℕ} {e : RouteItemsEnv}
    (hst : e.buf.stride = 6 * e.buf.fieldBits + 1)
    (hdisj_ic : itemSlotBitOff e.buf (e.lo + e.len) ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ itemSlotBitOff e.buf e.lo)
    (hk : k < e.len) (hb : b < e.cnt.numBuckets)
    (h1 : itemSlotBitOff e.buf (e.lo + k) ≤ off)
    (h2 : off + width ≤ itemDoneBitOff e.buf (e.lo + k)) :
    e.cnt.cntBitOff + b * e.cnt.cntBits + e.cnt.cntBits ≤ off ∨
      off + width ≤ e.cnt.cntBitOff + b * e.cnt.cntBits := by
  have hmb := Nat.mul_le_mul_right e.cnt.cntBits hb
  dsimp only [itemSlotBitOff, itemDoneBitOff] at hdisj_ic h1 h2 ⊢
  rcases hdisj_ic with ha | hbc
  · right
    stride_omega
  · left
    stride_omega

private theorem routeStep_cnt_disj_slot {k i : ℕ} {e : RouteItemsEnv}
    (hst : e.buf.stride = 6 * e.buf.fieldBits + 1)
    (hdisj_ic : itemSlotBitOff e.buf (e.lo + e.len) ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ itemSlotBitOff e.buf e.lo)
    (hi : i < e.len) (hk : k < e.cnt.numBuckets) :
    e.cnt.cntBitOff + k * e.cnt.cntBits + e.cnt.cntBits ≤ itemSlotBitOff e.buf (e.lo + i) ∨
      itemSlotBitOff e.buf (e.lo + i) + 4 * e.buf.fieldBits ≤
        e.cnt.cntBitOff + k * e.cnt.cntBits := by
  have hmk := Nat.mul_le_mul_right e.cnt.cntBits hk
  dsimp only [itemSlotBitOff] at hdisj_ic ⊢
  rcases hdisj_ic with ha | hb
  · right
    stride_omega
  · left
    stride_omega

private theorem routeItemStep_write_ft {w totalBits cap i xL' xR' qCur curCnt : ℕ}
    {e : RouteItemsEnv} {s s_rt : Memory.State} (he : ItemBufValid w totalBits cap e.buf s)
    (hce : BucketCntValid w totalBits e.cnt s) (hsb : e.cnt.streamBase = e.buf.streamBase)
    (hsrt_fr : s_rt.frontier = s.frontier) (hsrt_wf : Memory.WellFormed w s_rt)
    (hsrt_mem : ∀ a, e.buf.streamBase ≤ a →
      a < e.buf.streamBase + packedWords totalBits 1 w → s_rt.mem a = s.mem a)
    (hlo : e.lo + e.len ≤ cap) (hi : i < e.len) (hlen_c : e.len < 2 ^ e.cnt.cntBits)
    (hdisj_ic : itemSlotBitOff e.buf (e.lo + e.len) ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ itemSlotBitOff e.buf e.lo)
    (b : Fin e.cnt.numBuckets) (hxl_lt : xL' < 2 ^ e.buf.fieldBits)
    (hxr_lt : xR' < 2 ^ e.buf.fieldBits) (hq_lt : qCur < 2 ^ e.buf.fieldBits)
    (huc_lt : e.baseChild + b.val < 2 ^ e.buf.fieldBits)
    (hcnt_le : curCnt < e.len)
    (hcnt_b0 : readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits)
      e.cnt.cntBits w s.mem = curCnt) :
    let t := readItemTuple e.buf s.mem (e.lo + i)
    let cOff := e.cnt.cntBitOff + b.val * e.cnt.cntBits
    let S := Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)
    let prog : Memory.Prog ℕ := do
      writeItem4GenProg ((e.buf, e.lo + i), ((xL', xR'), (qCur, e.baseChild + b.val)))
      let cur ← readBitsAtGenProg ⟨e.cnt.streamBase, cOff, e.cnt.cntBits, e.cnt.w⟩
      writeBitsAtGenProg (⟨e.cnt.streamBase, cOff, e.cnt.cntBits, e.cnt.w⟩, cur + 1)
      pure (i + 1)
    ∃ s_w : Memory.State,
      (Memory.spec 0).clientState s_rt
        (writeItem4GenProg ((e.buf, e.lo + i), ((xL', xR'), (qCur, e.baseChild + b.val)))) =
          s_w ∧
      s_w.frontier = s_rt.frontier ∧
      readBitsAt e.cnt.streamBase cOff e.cnt.cntBits w s_w.mem = curCnt ∧
      Memory.FramedTriple w s_rt prog 22 S fun res s' =>
        res = i + 1 ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        readItemTuple e.buf s'.mem (e.lo + i) =
          { t with f0 := xL', f1 := xR', f2 := qCur, f3 := e.baseChild + b.val } ∧
        readBitsAt e.cnt.streamBase cOff e.cnt.cntBits w s'.mem = curCnt + 1 ∧
        (∀ c : Fin e.cnt.numBuckets, c ≠ b →
          readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + c.val * e.cnt.cntBits)
            e.cnt.cntBits w s'.mem =
            readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + c.val * e.cnt.cntBits)
              e.cnt.cntBits w s.mem) ∧
        (∀ j < e.len, j ≠ i →
          readItemTuple e.buf s'.mem (e.lo + j) = readItemTuple e.buf s.mem (e.lo + j)) ∧
        ∀ off width, off < totalBits →
          (off + width ≤ itemSlotBitOff e.buf (e.lo + i) ∨
            itemSlotBitOff e.buf (e.lo + i) + 4 * e.buf.fieldBits ≤ off) →
          (off + width ≤ e.cnt.cntBitOff ∨
            e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ off) →
          readBitsAt e.buf.streamBase off width w s'.mem =
            readBitsAt e.buf.streamBase off width w s.mem := by
  intro t cOff S prog
  obtain ⟨hew, hfb1, hfbw, hst, hbd, hfit_tb, hfr⟩ := he
  obtain ⟨hcew, hcb1, hcbw, _, hcbd, hcfr⟩ := hce
  have hw : 0 < w := by omega
  have hw4_ft := writeItem4GenProg_framedTriple (idx := e.lo + i)
    ⟨hew, hfb1, hfbw, hst, hbd, hfit_tb, hsrt_fr.symm ▸ hfr⟩ hsrt_wf (by omega)
    hxl_lt hxr_lt hq_lt huc_lt
  obtain ⟨⟨⟩, s_w, -, hw4_st, hw4_eq, -, -, hw4_fr, hw4_wf, hw4_tup, hw4_disj⟩ := hw4_ft.exists_eq
  have hsw_fr : s_w.frontier = s.frontier := hw4_fr.trans hsrt_fr
  have hmb := Nat.mul_le_mul_right e.cnt.cntBits b.isLt
  have hc_lt : cOff < totalBits := by
    dsimp only [cOff]
    stride_omega
  have hcnt_sw : readBitsAt e.cnt.streamBase cOff e.cnt.cntBits w s_w.mem = curCnt := by
    simpa only [cOff, hsb, hw4_disj _ _ (routeStep_cnt_disj_slot hst hdisj_ic hi b.isLt),
      readBitsAt_congr hw hc_lt hsrt_mem] using hcnt_b0
  have hrb := (readBitsAtGenProg_framedTriple
    (a := ⟨e.cnt.streamBase, cOff, e.cnt.cntBits, e.cnt.w⟩) hcew hw hc_lt
    (hsw_fr.symm ▸ hcfr)).frame_mono (Set.empty_subset S)
  have hwb := ((writeBitsAtGenProg_framedTriple
    (a := ⟨e.cnt.streamBase, cOff, e.cnt.cntBits, e.cnt.w⟩) (val := curCnt + 1)
    hcew hcbw hc_lt hw4_wf (hsw_fr.symm ▸ hcfr)).mono le_rfl
    fun r _ ht => (⟨Subsingleton.elim r (), ht⟩ : r = () ∧ _)).frame_mono
    (S' := S) (by rw [hsb])
  refine ⟨s_w, hw4_st, hw4_fr, hcnt_sw, ?_⟩
  dsimp only [prog]
  refine Memory.FramedTriple.mono (c := 16 + (2 + (4 + 0))) ?_ (by omega) fun _ _ h => h
  refine hw4_eq.call_eq Set.Subset.rfl (hrb.call_eq Set.Subset.rfl ?_)
  dsimp only
  rw [hcnt_sw]
  refine hwb.call_eq Set.Subset.rfl (Memory.FramedTriple.pure ?_)
  refine ⟨rfl, hsw_fr, hw4_wf.writeBitsAt hcbw _, ?_,
    readBitsAt_writeBitsAt_self _ _ _ _ _ ((by omega : curCnt + 1 ≤ e.len).trans_lt hlen_c),
    fun c hc => ?_, fun j hj hne => ?_, fun off width htb hsi hsc => routeStep_mem_disj hw hsb
      hsrt_mem hw4_disj htb hsi (hsc.elim (fun ha => Or.inr (ha.trans (Nat.le_add_right _ _)))
        fun hb => Or.inl (by
          dsimp only [cOff]
          stride_omega))⟩
  · have hmem_eq := readItemTuple_congr (e := e.buf) (mem := s_w.mem)
      (mem' := writeBitsAt e.cnt.streamBase cOff e.cnt.cntBits w s_w.mem (curCnt + 1))
      (idx := e.lo + i) fun off width h1 h2 => by
        rw [hew, hsb]
        exact readBitsAt_writeBitsAt_of_disjoint hw
          (routeStep_item_disj_cnt hst hdisj_ic hi b.isLt h1 h2) s_w.mem (curCnt + 1)
    have hself_eq := readItemTuple_congr (e := e.buf) (mem := s.mem) (mem' := s_rt.mem)
      (idx := e.lo + i) fun off width _ h2' => hew ▸ readBitsAt_congr hw (by
        dsimp only [itemDoneBitOff] at h2'
        stride_omega) hsrt_mem
    rw [hmem_eq, hw4_tup, hself_eq]
  · have hmc := Nat.mul_le_mul_right e.cnt.cntBits c.isLt
    simpa only [hsb] using routeStep_mem_disj hw hsb hsrt_mem hw4_disj (by stride_omega)
      (routeStep_cnt_disj_slot hst hdisj_ic hi c.isLt) (by
        dsimp only [cOff]
        exact (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hc)).elim
          (fun _ => Or.inr (by stride_omega)) fun _ => Or.inl (by stride_omega))
  · exact readItemTuple_eq_of_step_disj hew hst hne fun off width h1 h2 hsep =>
      routeStep_mem_disj hw hsb hsrt_mem hw4_disj (by
        dsimp only [itemDoneBitOff] at h2
        stride_omega) hsep (routeStep_item_disj_cnt hst hdisj_ic hj b.isLt h1 h2)

private theorem routeItemStep_ft {P : TreeSchedule}
    {w totalBits cap clmulBase scratchBase n_clmul nodeBitOff ℓ i curCnt : ℕ}
    {e : RouteItemsEnv} {s : Memory.State}
    (he : ItemBufValid w totalBits cap e.buf s) (hce : BucketCntValid w totalBits e.cnt s)
    (hsb : e.cnt.streamBase = e.buf.streamBase) (hwf : Memory.WellFormed w s)
    (hr : SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s)
    (hdisj_cl : Disjoint (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w))
      (Set.Ico clmulBase (clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (h1 : 1 ≤ ℓ) (hℓ : ℓ < P.depth)
    (hlo : e.lo + e.len ≤ cap) (hi : i < e.len) (hlen_c : e.len < 2 ^ e.cnt.cntBits)
    (hilo : e.isLvlOne = if ℓ = 1 then 1 else 0) (hrem_w : e.remPrev < w)
    (hbb_eq : e.branchBits = P.branchBits ℓ) (hmb_eq : e.maskBranch = 2 ^ e.branchBits - 1)
    (hnb_eq : e.cnt.numBuckets = 2 ^ e.branchBits) (hids_eq : e.idBitsSucc = P.idBits (ℓ + 1))
    (hmids_eq : e.maskIdSucc = 2 ^ e.idBitsSucc - 1)
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (hdisj_ic : itemSlotBitOff e.buf (e.lo + e.len) ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ itemSlotBitOff e.buf e.lo)
    (htp_eq : e.tp = mkIdTriParams P ℓ w e.buf.streamBase nodeBitOff clmulBase scratchBase n_clmul)
    (hrp_eq : e.rp = mkRouterEvalParams P ℓ w e.buf.streamBase
      (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
      clmulBase scratchBase n_clmul)
    (hb_fb : e.baseChild + 2 ^ P.branchBits ℓ ≤ 2 ^ e.buf.fieldBits)
    (hids_fb : P.idBits (ℓ + 1) ≤ e.buf.fieldBits) (hrem_fb : P.remBits ℓ ≤ e.buf.fieldBits)
    (hx_lt : let t := readItemTuple e.buf s.mem (e.lo + i)
      t.f0 < 2 ^ P.idBits ℓ ∧ t.f1 < P.idCompRightUniv ℓ ∧
      (ℓ = 1 ∨ t.f2 * 2 ^ e.remPrev + t.f1 < 2 ^ e.buf.fieldBits))
    (hcnt_le : curCnt < e.len)
    (hcnt_eq : ∀ b : Fin e.cnt.numBuckets, b.val = ((FeistelPerm.idCompressorHead (P.idBits ℓ)
      (P.idCompRightUniv ℓ) (extractIdSeed P ℓ e.buf.streamBase nodeBitOff n_clmul w s.mem)
      (⟨(readItemTuple e.buf s.mem (e.lo + i)).f0, hx_lt.1⟩,
       ⟨(readItemTuple e.buf s.mem (e.lo + i)).f1, hx_lt.2.1⟩)).val % 2 ^ P.branchBits ℓ) ^^^
      (P.routerRound ℓ (extractRouterSeed P ℓ e.buf.streamBase
        (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
        n_clmul w s.mem) ⟨(FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
        (extractIdSeed P ℓ e.buf.streamBase nodeBitOff n_clmul w s.mem)
        (⟨(readItemTuple e.buf s.mem (e.lo + i)).f0, hx_lt.1⟩,
         ⟨(readItemTuple e.buf s.mem (e.lo + i)).f1, hx_lt.2.1⟩)).val /
        2 ^ P.branchBits ℓ, by
        have hsL := P.idBits_step_le ℓ h1 hℓ
        have hru : P.routerRightUniv ℓ = 2 ^ (P.idBits ℓ - P.branchBits ℓ) := by
          dsimp only [TreeSchedule.routerRightUniv]
          rw [ite_eq_right (by omega)]
        rw [hru]
        exact Nat.div_lt_of_lt_mul (by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          exact (FeistelPerm.idCompressorHead _ _ _ _).isLt)⟩).val →
      readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits)
        e.cnt.cntBits w s.mem = curCnt) :
    let t := readItemTuple e.buf s.mem (e.lo + i)
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)
    let idS := extractIdSeed P ℓ e.buf.streamBase nodeBitOff n_clmul w s.mem
    let rS := extractRouterSeed P ℓ e.buf.streamBase (nodeBitOff + idB) n_clmul w s.mem
    let idVal := (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
      idS (⟨t.f0, hx_lt.1⟩, ⟨t.f1, hx_lt.2.1⟩)).val
    let hiB := idVal / 2 ^ P.branchBits ℓ
    let r := (P.routerRound ℓ rS ⟨hiB, by
      have hsL := P.idBits_step_le ℓ h1 hℓ
      have hru : P.routerRightUniv ℓ = 2 ^ (P.idBits ℓ - P.branchBits ℓ) := by
        dsimp only [TreeSchedule.routerRightUniv]
        rw [ite_eq_right (by omega)]
      rw [hru]
      exact Nat.div_lt_of_lt_mul (by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        exact (FeistelPerm.idCompressorHead _ _ _ _).isLt)⟩).val
    let b : Fin e.cnt.numBuckets := ⟨(idVal % 2 ^ P.branchBits ℓ) ^^^ r, by
      rw [hnb_eq, hbb_eq]
      exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (Fin.isLt _)⟩
    let qCur := if ℓ = 1 then t.f1 else t.f2 * 2 ^ e.remPrev + t.f1
    let S := triScratchSet w e.tp ∪ routerScratchSet w e.rp ∪
      Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)
    RouteItemStepPre w (e, i) s ∧
    Memory.FramedTriple w s (routeItemStepProg (e, i))
      (idCompressorCostBound P ℓ n_clmul + routerRoundCostBound P ℓ n_clmul + 34) S fun res s' =>
      res = i + 1 ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s' ∧
      readItemTuple e.buf s'.mem (e.lo + i) =
        { t with
          f0 := hiB % 2 ^ P.idBits (ℓ + 1), f1 := hiB / 2 ^ P.idBits (ℓ + 1),
          f2 := qCur, f3 := e.baseChild + b.val } ∧
      readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits)
        e.cnt.cntBits w s'.mem = curCnt + 1 ∧
      (∀ c : Fin e.cnt.numBuckets, c ≠ b →
        readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + c.val * e.cnt.cntBits)
          e.cnt.cntBits w s'.mem =
          readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + c.val * e.cnt.cntBits)
            e.cnt.cntBits w s.mem) ∧
      (∀ j < e.len, j ≠ i →
        readItemTuple e.buf s'.mem (e.lo + j) = readItemTuple e.buf s.mem (e.lo + j)) ∧
      ∀ off width, off < totalBits →
        (off + width ≤ itemSlotBitOff e.buf (e.lo + i) ∨
          itemSlotBitOff e.buf (e.lo + i) + 4 * e.buf.fieldBits ≤ off) →
        (off + width ≤ e.cnt.cntBitOff ∨
          e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ off) →
        readBitsAt e.buf.streamBase off width w s'.mem =
          readBitsAt e.buf.streamBase off width w s.mem := by
  intro t idB idS rS idVal hiB r b qCur S
  obtain ⟨r', s_rt, hid_pre, ⟨hid_res, hid_fr, hrr_pre, hrr_res, hrr_st⟩, hr_eq, hr_lt,
    hsrt_fr, hsrt_wf, hsrt_rdy, hsrt_mem, heval_ft⟩ :=
    routeStep_eval_ft he hwf hr h1 hℓ hlo hi hilo hrem_w hbb_eq hmb_eq hnb_eq hids_eq hseed_bd
      htp_eq hrp_eq hb_fb hids_fb hrem_fb hx_lt
  obtain ⟨-, hid_w, -, -, hxl_lt, hxr_lt, hq_if, hq_lt, hbr_bd⟩ :=
    routeStep_eval_bounds he hr h1 hℓ hilo hbb_eq hmb_eq hnb_eq hids_eq hseed_bd hb_fb
      hids_fb hrem_fb hx_lt (fun _ _ _ => rfl)
  have hb_eq : (idVal &&& e.maskBranch) ^^^ r' = b.val := by
    rw [hmb_eq, hbb_eq, Nat.and_two_pow_sub_one_eq_mod, hr_eq]
  have hxl_eq : (idVal >>> e.branchBits) &&& e.maskIdSucc = hiB % 2 ^ P.idBits (ℓ + 1) := by
    rw [hmids_eq, hids_eq, Nat.shiftRight_eq_div_pow, hbb_eq, Nat.and_two_pow_sub_one_eq_mod]
  have hxr_eq : (idVal >>> e.branchBits) >>> e.idBitsSucc = hiB / 2 ^ P.idBits (ℓ + 1) := by
    rw [Nat.shiftRight_eq_div_pow, hbb_eq, Nat.shiftRight_eq_div_pow, hids_eq]
  obtain ⟨s_w, hw4_st, hw4_fr, hcnt_sw, hwrite_ft⟩ :=
    routeItemStep_write_ft he hce hsb hsrt_fr hsrt_wf hsrt_mem hlo hi hlen_c hdisj_ic b hxl_lt
      hxr_lt hq_lt (hb_eq ▸ (hbr_bd r' hr_lt).2) hcnt_le (hcnt_eq b rfl)
  obtain ⟨_, s_end, hres_end, -, hw_eq, hw_mod, hres_w, hfr_w, hwf_w, htup_w,
    hc_w, hne_w, hj_w, hdisj_w⟩ := hwrite_ft.exists_eq
  refine ⟨⟨totalBits, cap, he, hce, hsb, hlo, hi, hrem_w, hbb_eq ▸ hr.branchBits_lt hℓ, hmb_eq,
    hnb_eq, hids_eq ▸ hr.idBits_lt (by omega) hℓ, hmids_eq, hid_pre, ?_⟩, ?_⟩
  · rw [hid_res]
    refine ⟨hid_w, hid_fr, ?_,
      (by rw [Nat.shiftRight_eq_div_pow, hbb_eq] : idVal >>> e.branchBits = hiB) ▸ hrr_pre, ?_⟩
    · exact hx_lt.2.2.elim (fun h11 => Or.inl (hilo.trans (ite_eq_left h11)))
        fun h => Or.inr ((Nat.shiftLeft_eq _ _).symm ▸ h)
    · rw [hrr_res, hrr_st]
      dsimp only
      rw [hb_eq, hq_if, hxl_eq, hxr_eq, hw4_st]
      exact ⟨hbb_eq ▸ hr_lt, hsrt_fr, hw4_fr.trans hsrt_fr, hb_eq ▸ (hbr_bd r' hr_lt).2,
        hcnt_sw ▸ (by omega : curCnt + 1 ≤ e.len).trans_lt hlen_c⟩
  · have hstep_eq : routeItemStepProg (e, i) = (do
        let (tup, idVal', r) ← (do
          let tup ← readItemTupleGenProg (e.buf, e.lo + i)
          let (idVal', _) ← idCompressorGenProg (e.tp, (tup.f0, tup.f1))
          let r ← routerRoundGenProg (e.rp, idVal' >>> e.branchBits)
          pure (tup, idVal', r))
        let qCur := if e.isLvlOne = 1 then tup.f1 else (tup.f2 <<< e.remPrev) + tup.f1
        let b := (idVal' &&& e.maskBranch) ^^^ r
        let hiB := idVal' >>> e.branchBits
        writeItem4GenProg ((e.buf, e.lo + i),
          ((hiB &&& e.maskIdSucc, hiB >>> e.idBitsSucc), (qCur, e.baseChild + b)))
        let cOff := e.cnt.cntBitOff + b * e.cnt.cntBits
        let cur ← readBitsAtGenProg ⟨e.cnt.streamBase, cOff, e.cnt.cntBits, e.cnt.w⟩
        writeBitsAtGenProg (⟨e.cnt.streamBase, cOff, e.cnt.cntBits, e.cnt.w⟩, cur + 1)
        pure (i + 1)) := by
      unfold routeItemStepProg
      by_cases hlvl : e.isLvlOne = 1 <;> simp only [hlvl, ↓reduceIte, bind_assoc, pure_bind]
    rw [hstep_eq]
    have hpost := hsrt_rdy.congr_outside ((hsrt_fr.trans hfr_w.symm) ▸ le_rfl) fun a h1' h2' =>
      hw_mod.2 a (lt_of_lt_of_le (by omega) hsrt_rdy.hfr_cl)
        (Set.disjoint_right.mp hdisj_cl ⟨h1', h2'⟩)
    exact (heval_ft.call_eq Set.subset_union_left (by
      dsimp only
      rw [hb_eq, hq_if, hxl_eq, hxr_eq]
      exact (hw_eq.frame_mono (S' := S) Set.subset_union_right).mono le_rfl
        fun res s' ⟨hr1, hs'⟩ => hr1 ▸ hs' ▸
          ⟨hres_w, hfr_w, hwf_w, hpost, htup_w, hc_w, hne_w, hj_w, hdisj_w⟩)).mono
      (by omega) fun _ _ h => h

private def seen {len numB : ℕ} (bkt : Fin len → Fin numB) (i : ℕ) (b : Fin numB) : ℕ :=
  (Finset.univ.filter fun j : Fin len => j.val < i ∧ bkt j = b).card

private theorem seen_succ {len numB : ℕ} (bkt : Fin len → Fin numB) {k : ℕ} (hk : k < len)
    (b : Fin numB) :
    seen bkt (k + 1) b = seen bkt k b + if bkt ⟨k, hk⟩ = b then 1 else 0 := by
  dsimp only [seen]
  have := Fin.sum_filter_val_lt_succ hk (fun j => bkt j = b) (fun _ => (1 : ℕ))
  simpa only [Finset.card_eq_sum_ones, smul_eq_mul, mul_one] using this

private theorem routeItemsLoop_step {P : TreeSchedule}
    {w totalBits cap clmulBase scratchBase n_clmul nodeBitOff ℓ k : ℕ}
    {e : RouteItemsEnv} {s₀ s : Memory.State}
    (he : ItemBufValid w totalBits cap e.buf s₀) (hce : BucketCntValid w totalBits e.cnt s₀)
    (hsb : e.cnt.streamBase = e.buf.streamBase)
    (hr : SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s₀)
    (hdisj_cl : Disjoint (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w))
      (Set.Ico clmulBase (clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (h1 : 1 ≤ ℓ) (hℓ : ℓ < P.depth)
    (hlo_len : e.lo + e.len ≤ cap) (hlen_c : e.len < 2 ^ e.cnt.cntBits)
    (hilo : e.isLvlOne = if ℓ = 1 then 1 else 0) (hrem_w : e.remPrev < w)
    (hbb_eq : e.branchBits = P.branchBits ℓ) (hmb_eq : e.maskBranch = 2 ^ e.branchBits - 1)
    (hnb_eq : e.cnt.numBuckets = 2 ^ e.branchBits) (hids_eq : e.idBitsSucc = P.idBits (ℓ + 1))
    (hmids_eq : e.maskIdSucc = 2 ^ e.idBitsSucc - 1)
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (hdisj_si : nodeBitOff + P.nodeHashSeedBits ℓ ≤ itemSlotBitOff e.buf e.lo ∨
      itemSlotBitOff e.buf (e.lo + e.len) ≤ nodeBitOff)
    (hdisj_sc : nodeBitOff + P.nodeHashSeedBits ℓ ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ nodeBitOff)
    (hdisj_ic : itemSlotBitOff e.buf (e.lo + e.len) ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ itemSlotBitOff e.buf e.lo)
    (htp_eq : e.tp = mkIdTriParams P ℓ w e.buf.streamBase nodeBitOff clmulBase scratchBase n_clmul)
    (hrp_eq : e.rp = mkRouterEvalParams P ℓ w e.buf.streamBase
      (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
      clmulBase scratchBase n_clmul)
    (hb_fb : e.baseChild + 2 ^ P.branchBits ℓ ≤ 2 ^ e.buf.fieldBits)
    (hids_fb : P.idBits (ℓ + 1) ≤ e.buf.fieldBits) (hrem_fb : P.remBits ℓ ≤ e.buf.fieldBits)
    (hx_rep : ∀ i : Fin e.len,
      let t := readItemTuple e.buf s₀.mem (e.lo + i.val)
      t.f0 < 2 ^ P.idBits ℓ ∧ t.f1 < P.idCompRightUniv ℓ ∧
      (ℓ = 1 ∨ t.f2 * 2 ^ e.remPrev + t.f1 < 2 ^ e.buf.fieldBits))
    (hk : k < e.len) (hfr_s : s.frontier = s₀.frontier) (hwf_s : Memory.WellFormed w s)
    (hr_s : SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s)
    (hdone : ∀ j : Fin e.len, j.val < k →
      let idS := extractIdSeed P ℓ e.buf.streamBase nodeBitOff n_clmul w s₀.mem
      let idB := FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)
      let rS := extractRouterSeed P ℓ e.buf.streamBase (nodeBitOff + idB) n_clmul w s₀.mem
      let t₀ := readItemTuple e.buf s₀.mem (e.lo + j.val)
      let idVal := (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
        idS (⟨t₀.f0, (hx_rep j).1⟩, ⟨t₀.f1, (hx_rep j).2.1⟩)).val
      let hiB := idVal / 2 ^ P.branchBits ℓ
      let r := (P.routerRound ℓ rS ⟨hiB, by
        have hsL := P.idBits_step_le ℓ h1 hℓ
        have hru : P.routerRightUniv ℓ = 2 ^ (P.idBits ℓ - P.branchBits ℓ) := by
          dsimp only [TreeSchedule.routerRightUniv]
          rw [ite_eq_right (by omega)]
        rw [hru]
        exact Nat.div_lt_of_lt_mul (by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          exact (FeistelPerm.idCompressorHead _ _ _ _).isLt)⟩).val
      let b := (idVal % 2 ^ P.branchBits ℓ) ^^^ r
      let qCur := if ℓ = 1 then t₀.f1 else t₀.f2 * 2 ^ e.remPrev + t₀.f1
      readItemTuple e.buf s.mem (e.lo + j.val) =
        { t₀ with
          f0 := hiB % 2 ^ P.idBits (ℓ + 1), f1 := hiB / 2 ^ P.idBits (ℓ + 1),
          f2 := qCur, f3 := e.baseChild + b })
    (hrem : ∀ j : Fin e.len, k ≤ j.val →
      readItemTuple e.buf s.mem (e.lo + j.val) = readItemTuple e.buf s₀.mem (e.lo + j.val))
    (hcnt_s : ∀ b : Fin e.cnt.numBuckets,
      readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits)
        e.cnt.cntBits w s.mem =
        (Finset.univ.filter fun j : Fin e.len => j.val < k ∧
          ((FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
            (extractIdSeed P ℓ e.buf.streamBase nodeBitOff n_clmul w s₀.mem)
            (⟨(readItemTuple e.buf s₀.mem (e.lo + j.val)).f0, (hx_rep j).1⟩,
             ⟨(readItemTuple e.buf s₀.mem (e.lo + j.val)).f1, (hx_rep j).2.1⟩)).val %
              2 ^ P.branchBits ℓ) ^^^
          (P.routerRound ℓ (extractRouterSeed P ℓ e.buf.streamBase
            (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
            n_clmul w s₀.mem) ⟨(FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
            (extractIdSeed P ℓ e.buf.streamBase nodeBitOff n_clmul w s₀.mem)
            (⟨(readItemTuple e.buf s₀.mem (e.lo + j.val)).f0, (hx_rep j).1⟩,
             ⟨(readItemTuple e.buf s₀.mem (e.lo + j.val)).f1, (hx_rep j).2.1⟩)).val /
            2 ^ P.branchBits ℓ, by
            have hsL := P.idBits_step_le ℓ h1 hℓ
            have hru : P.routerRightUniv ℓ = 2 ^ (P.idBits ℓ - P.branchBits ℓ) := by
              dsimp only [TreeSchedule.routerRightUniv]
              rw [ite_eq_right (by omega)]
            rw [hru]
            exact Nat.div_lt_of_lt_mul (by
              rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
              exact (FeistelPerm.idCompressorHead _ _ _ _).isLt)⟩).val = b.val).card)
    (hdisj_s : ∀ off width, off < totalBits →
      (off + width ≤ itemSlotBitOff e.buf e.lo ∨ itemSlotBitOff e.buf (e.lo + e.len) ≤ off) →
      (off + width ≤ e.cnt.cntBitOff ∨
        e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ off) →
      readBitsAt e.buf.streamBase off width w s.mem =
        readBitsAt e.buf.streamBase off width w s₀.mem) :
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)
    let idS := extractIdSeed P ℓ e.buf.streamBase nodeBitOff n_clmul w s₀.mem
    let rS := extractRouterSeed P ℓ e.buf.streamBase (nodeBitOff + idB) n_clmul w s₀.mem
    let bkt : Fin e.len → Fin e.cnt.numBuckets := fun j =>
      let t₀ := readItemTuple e.buf s₀.mem (e.lo + j.val)
      let idVal := (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
        idS (⟨t₀.f0, (hx_rep j).1⟩, ⟨t₀.f1, (hx_rep j).2.1⟩)).val
      ⟨(idVal % 2 ^ P.branchBits ℓ) ^^^
        (P.routerRound ℓ rS ⟨idVal / 2 ^ P.branchBits ℓ, by
          have hsL := P.idBits_step_le ℓ h1 hℓ
          have hru : P.routerRightUniv ℓ = 2 ^ (P.idBits ℓ - P.branchBits ℓ) := by
            dsimp only [TreeSchedule.routerRightUniv]
            rw [ite_eq_right (by omega)]
          rw [hru]
          exact Nat.div_lt_of_lt_mul (by
            rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
            exact (FeistelPerm.idCompressorHead _ _ _ _).isLt)⟩).val,
        by
          rw [hnb_eq, hbb_eq]
          exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (Fin.isLt _)⟩
    let S := triScratchSet w e.tp ∪ routerScratchSet w e.rp ∪
      Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)
    RouteItemStepPre w (e, k) s ∧
    Memory.FramedTriple w s (routeItemStepProg (e, k))
      (idCompressorCostBound P ℓ n_clmul + routerRoundCostBound P ℓ n_clmul + 34) S fun res s' =>
      res = k + 1 ∧ s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s' ∧
      (∀ j : Fin e.len, j.val < k + 1 →
        let t₀ := readItemTuple e.buf s₀.mem (e.lo + j.val)
        let idVal := (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
          idS (⟨t₀.f0, (hx_rep j).1⟩, ⟨t₀.f1, (hx_rep j).2.1⟩)).val
        let hiB := idVal / 2 ^ P.branchBits ℓ
        let qCur := if ℓ = 1 then t₀.f1 else t₀.f2 * 2 ^ e.remPrev + t₀.f1
        readItemTuple e.buf s'.mem (e.lo + j.val) =
          { t₀ with
            f0 := hiB % 2 ^ P.idBits (ℓ + 1), f1 := hiB / 2 ^ P.idBits (ℓ + 1),
            f2 := qCur, f3 := e.baseChild + (bkt j).val }) ∧
      (∀ j : Fin e.len, k + 1 ≤ j.val →
        readItemTuple e.buf s'.mem (e.lo + j.val) = readItemTuple e.buf s₀.mem (e.lo + j.val)) ∧
      (∀ b : Fin e.cnt.numBuckets,
        readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits)
          e.cnt.cntBits w s'.mem = seen bkt (k + 1) b) ∧
      (∀ off width, off < totalBits →
        (off + width ≤ itemSlotBitOff e.buf e.lo ∨ itemSlotBitOff e.buf (e.lo + e.len) ≤ off) →
        (off + width ≤ e.cnt.cntBitOff ∨
          e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ off) →
        readBitsAt e.buf.streamBase off width w s'.mem =
          readBitsAt e.buf.streamBase off width w s₀.mem) := by
  intro idB idS rS bkt S
  obtain ⟨hew, hfb1, hfbw, hst, hbd, hfit_tb, hfr⟩ := he
  obtain ⟨hcew, hcb1, hcbw, _, hcbd, hcfr⟩ := hce
  let iF : Fin e.len := ⟨k, hk⟩
  have hcur_eq : readItemTuple e.buf s.mem (e.lo + k) = readItemTuple e.buf s₀.mem (e.lo + k) :=
    hrem iF le_rfl
  obtain ⟨hid_s, hr_s_eq⟩ := routeSeeds_eq_of_disj hr h1 hℓ hseed_bd fun pos hp1 hp2 =>
    hdisj_s pos 1 (by omega)
      (hdisj_si.elim (fun ha => Or.inl (by omega)) (fun hb => Or.inr (by omega)))
      (hdisj_sc.elim (fun ha => Or.inl (by omega)) (fun hb => Or.inr (by omega)))
  have he_s : ItemBufValid w totalBits cap e.buf s :=
    ⟨hew, hfb1, hfbw, hst, hbd, hfit_tb, hfr_s.symm ▸ hfr⟩
  have hce_s : BucketCntValid w totalBits e.cnt s :=
    ⟨hcew, hcb1, hcbw, hfit_tb, hcbd, hfr_s.symm ▸ hcfr⟩
  have hseen_lt : seen bkt k (bkt iF) < e.len :=
    (bucketRank_lt_count bkt iF).trans_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _))
  have hx_s := hx_rep iF
  rw [← hcur_eq] at hx_s
  obtain ⟨hpre, hstep⟩ := routeItemStep_ft he_s hce_s hsb hwf_s hr_s hdisj_cl h1 hℓ hlo_len hk
    hlen_c hilo hrem_w hbb_eq hmb_eq hnb_eq hids_eq hmids_eq hseed_bd hdisj_ic htp_eq hrp_eq
    hb_fb hids_fb hrem_fb hx_s hseen_lt fun c hc => by
      have hcb : c = bkt iF := Fin.ext (by
        dsimp only [iF, idB, idS, rS, bkt]
        simpa only [hid_s, hr_s_eq, hcur_eq] using hc)
      rw [hcnt_s c, hcb]
      rfl
  refine ⟨hpre, hstep.mono le_rfl fun r s' ⟨hr_eq, hfr', hwf', hr', htup', hcnt_b,
      hcnt_ne, hother, hdisj'⟩ => ?_⟩
  refine ⟨hr_eq, hfr'.trans hfr_s, hwf', hr', fun j hj => ?_, fun j hj => ?_, fun c => ?_,
    fun off width htb hsi hsc => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · rw [hother j.val j.isLt hlt.ne]
      exact hdone j hlt
    · have hj_eq : j = iF := Fin.ext heq
      subst hj_eq
      dsimp only [iF, idB, idS, rS, bkt]
      simpa only [hid_s, hr_s_eq, hcur_eq] using htup'
  · rw [hother j.val j.isLt (by omega)]
    exact hrem j (by omega)
  · rw [seen_succ bkt hk c]
    by_cases hcb : bkt iF = c
    · subst hcb
      rw [ite_eq_left rfl]
      dsimp only [iF, idB, idS, rS, bkt]
      simpa only [hid_s, hr_s_eq, hcur_eq] using hcnt_b
    · rw [ite_eq_right hcb, Nat.add_zero]
      rw [hcnt_ne c fun h => hcb (Fin.ext (by
        dsimp only [iF, idB, idS, rS, bkt]
        simpa only [hid_s, hr_s_eq, hcur_eq] using congrArg Fin.val h.symm)), hcnt_s c]
      congr 1
  · exact (hdisj' off width htb
      (hsi.elim (fun ha => Or.inl (ha.trans (by
          dsimp only [itemSlotBitOff]
          stride_omega)))
        (fun hb => Or.inr (le_trans (by
          dsimp only [itemSlotBitOff]
          stride_omega) hb))) hsc).trans
      (hdisj_s off width htb hsi hsc)

private theorem routeItemsLoop_spec {P : TreeSchedule}
    {w totalBits cap clmulBase scratchBase n_clmul nodeBitOff ℓ : ℕ}
    {e : RouteItemsEnv} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (he : ItemBufValid w totalBits cap e.buf s₀)
    (hce : BucketCntValid w totalBits e.cnt s₀) (hsb : e.cnt.streamBase = e.buf.streamBase)
    (hr : SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s₀)
    (hdisj_cl : Disjoint (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w))
      (Set.Ico clmulBase (clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (h1 : 1 ≤ ℓ) (hℓ : ℓ < P.depth)
    (hlo_len : e.lo + e.len ≤ cap) (hlen_c : e.len < 2 ^ e.cnt.cntBits)
    (hilo : e.isLvlOne = if ℓ = 1 then 1 else 0) (hrem_w : e.remPrev < w)
    (hbb_eq : e.branchBits = P.branchBits ℓ) (hmb_eq : e.maskBranch = 2 ^ e.branchBits - 1)
    (hnb_eq : e.cnt.numBuckets = 2 ^ e.branchBits) (hids_eq : e.idBitsSucc = P.idBits (ℓ + 1))
    (hmids_eq : e.maskIdSucc = 2 ^ e.idBitsSucc - 1)
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (hdisj_si : nodeBitOff + P.nodeHashSeedBits ℓ ≤ itemSlotBitOff e.buf e.lo ∨
      itemSlotBitOff e.buf (e.lo + e.len) ≤ nodeBitOff)
    (hdisj_sc : nodeBitOff + P.nodeHashSeedBits ℓ ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ nodeBitOff)
    (hdisj_ic : itemSlotBitOff e.buf (e.lo + e.len) ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ itemSlotBitOff e.buf e.lo)
    (htp_eq : e.tp = mkIdTriParams P ℓ w e.buf.streamBase nodeBitOff clmulBase scratchBase n_clmul)
    (hrp_eq : e.rp = mkRouterEvalParams P ℓ w e.buf.streamBase
      (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
      clmulBase scratchBase n_clmul)
    (hcnt0 : ∀ b : Fin e.cnt.numBuckets,
      readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits)
        e.cnt.cntBits w s₀.mem = 0)
    (hb_fb : e.baseChild + 2 ^ P.branchBits ℓ ≤ 2 ^ e.buf.fieldBits)
    (hids_fb : P.idBits (ℓ + 1) ≤ e.buf.fieldBits) (hrem_fb : P.remBits ℓ ≤ e.buf.fieldBits)
    (hx_rep : ∀ i : Fin e.len,
      let t := readItemTuple e.buf s₀.mem (e.lo + i.val)
      t.f0 < 2 ^ P.idBits ℓ ∧ t.f1 < P.idCompRightUniv ℓ ∧
      (ℓ = 1 ∨ t.f2 * 2 ^ e.remPrev + t.f1 < 2 ^ e.buf.fieldBits)) :
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)
    let idS := extractIdSeed P ℓ e.buf.streamBase nodeBitOff n_clmul w s₀.mem
    let rS := extractRouterSeed P ℓ e.buf.streamBase (nodeBitOff + idB) n_clmul w s₀.mem
    let idVal : Fin e.len → ℕ := fun i =>
      let t := readItemTuple e.buf s₀.mem (e.lo + i.val)
      (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
        idS (⟨t.f0, (hx_rep i).1⟩, ⟨t.f1, (hx_rep i).2.1⟩)).val
    let hiB : Fin e.len → ℕ := fun i => idVal i / 2 ^ P.branchBits ℓ
    let bkt : Fin e.len → Fin e.cnt.numBuckets := fun i =>
      ⟨(idVal i % 2 ^ P.branchBits ℓ) ^^^
        (P.routerRound ℓ rS ⟨hiB i, by
          have hsL := P.idBits_step_le ℓ h1 hℓ
          have hru : P.routerRightUniv ℓ = 2 ^ (P.idBits ℓ - P.branchBits ℓ) := by
            dsimp only [TreeSchedule.routerRightUniv]
            rw [ite_eq_right (by omega)]
          rw [hru]
          exact Nat.div_lt_of_lt_mul (by
            rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
            exact (FeistelPerm.idCompressorHead _ _ _ _).isLt)⟩).val,
        by
          rw [hnb_eq, hbb_eq]
          exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (Fin.isLt _)⟩
    let S := triScratchSet w e.tp ∪ routerScratchSet w e.rp ∪
      Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)
    iterationSafe routeItemStepProg RouteItemStepPre w e e.len 0 s₀ ∧
    Memory.FramedTriple w s₀ (routeItemsLoopProg ((e, 0), e.len))
      (e.len * (idCompressorCostBound P ℓ n_clmul + routerRoundCostBound P ℓ n_clmul + 34)) S
      fun _ s' =>
        s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
        SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s' ∧
        (∀ i : Fin e.len,
          let t₀ := readItemTuple e.buf s₀.mem (e.lo + i.val)
          let qCur := if ℓ = 1 then t₀.f1 else t₀.f2 * 2 ^ e.remPrev + t₀.f1
          readItemTuple e.buf s'.mem (e.lo + i.val) =
            { t₀ with
              f0 := hiB i % 2 ^ P.idBits (ℓ + 1), f1 := hiB i / 2 ^ P.idBits (ℓ + 1),
              f2 := qCur, f3 := e.baseChild + (bkt i).val }) ∧
        (∀ b : Fin e.cnt.numBuckets,
          readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits)
            e.cnt.cntBits w s'.mem = bucketCount bkt b) ∧
        (∀ off width, off < totalBits →
          (off + width ≤ itemSlotBitOff e.buf e.lo ∨
            itemSlotBitOff e.buf (e.lo + e.len) ≤ off) →
          (off + width ≤ e.cnt.cntBitOff ∨
            e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ off) →
          readBitsAt e.buf.streamBase off width w s'.mem =
            readBitsAt e.buf.streamBase off width w s₀.mem) := by
  intro idB idS rS idVal hiB bkt S
  let inv (k cur : ℕ) (s : Memory.State) : Prop :=
    cur = k ∧ s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
    SeedEvalReady P w totalBits e.buf.streamBase clmulBase scratchBase n_clmul s ∧
    (∀ j : Fin e.len, j.val < k →
      let t₀ := readItemTuple e.buf s₀.mem (e.lo + j.val)
      let qCur := if ℓ = 1 then t₀.f1 else t₀.f2 * 2 ^ e.remPrev + t₀.f1
      readItemTuple e.buf s.mem (e.lo + j.val) =
        { t₀ with
          f0 := hiB j % 2 ^ P.idBits (ℓ + 1), f1 := hiB j / 2 ^ P.idBits (ℓ + 1),
          f2 := qCur, f3 := e.baseChild + (bkt j).val }) ∧
    (∀ j : Fin e.len, k ≤ j.val →
      readItemTuple e.buf s.mem (e.lo + j.val) = readItemTuple e.buf s₀.mem (e.lo + j.val)) ∧
    (∀ b : Fin e.cnt.numBuckets,
      readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b.val * e.cnt.cntBits)
        e.cnt.cntBits w s.mem = seen bkt k b) ∧
    (∀ off width, off < totalBits →
      (off + width ≤ itemSlotBitOff e.buf e.lo ∨
        itemSlotBitOff e.buf (e.lo + e.len) ≤ off) →
      (off + width ≤ e.cnt.cntBitOff ∨
        e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ off) →
      readBitsAt e.buf.streamBase off width w s.mem =
        readBitsAt e.buf.streamBase off width w s₀.mem)
  unfold routeItemsLoopProg
  refine (fun ⟨hsafe, hft⟩ => ⟨hsafe, hft.mono (Nat.mul_comm _ _).le fun _ _ h => h⟩)
    (Memory.FramedTriple.iterate inv
      ⟨rfl, rfl, hwf₀, hr, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl,
        fun b => by simpa only [seen, Nat.not_lt_zero, false_and, Finset.filter_false,
          Finset.card_empty] using hcnt0 b,
        fun _ _ _ _ _ => rfl⟩
      (fun k hk cur s ⟨hcur, hfr_s, hwf_s, hr_s, hdone, hrem, hcnt_s, hdisj_s⟩ _ => by
        subst cur
        exact routeItemsLoop_step he hce hsb hr hdisj_cl h1 hℓ hlo_len hlen_c hilo hrem_w
          hbb_eq hmb_eq hnb_eq hids_eq hmids_eq hseed_bd hdisj_si hdisj_sc hdisj_ic htp_eq hrp_eq
          hb_fb hids_fb hrem_fb hx_rep hk hfr_s hwf_s hr_s hdone hrem hcnt_s hdisj_s)
      fun _ _ ⟨_, hfr, hwf, hr', hdone, _, hcnt_n, hdisj⟩ _ =>
        ⟨hfr, hwf, hr', fun i => hdone i i.isLt, fun b => by
          rw [hcnt_n b]
          dsimp only [seen, bucketCount]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          exact fun _ => j.isLt, hdisj⟩)

private theorem itemBufValid_of_fr {w totalBits cap : ℕ} {e : ItemBufEnv} {s s' : Memory.State}
    (he : ItemBufValid w totalBits cap e s) (hfr : s'.frontier = s.frontier) :
    ItemBufValid w totalBits cap e s' :=
  ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, hfr.symm ▸ he.2.2.2.2.2.2⟩

private theorem bucketCntValid_of_fr {w totalBits : ℕ} {e : BucketCntEnv} {s s' : Memory.State}
    (hce : BucketCntValid w totalBits e s) (hfr : s'.frontier = s.frontier) :
    BucketCntValid w totalBits e s' :=
  ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2.1, hce.2.2.2.2.1, hfr.symm ▸ hce.2.2.2.2.2⟩

/-- Full single-node inner-slice routing specification for `routeNodeSliceGenProg e`: zeros
bucket counters, routes every item in `[e.route.lo, e.route.lo + e.route.len)` (`1 ≤ ℓ < depth`),
computes exclusive bucket prefix sums, builds the stable rank permutation `bucketRankPerm bkt`,
and permutes the item buffer in place so each child `b < 2 ^ P.branchBits ℓ` occupies
`[lo + bucketPrefix bkt b, lo + bucketPrefix bkt b + bucketCount bkt b)`. -/
theorem routeNodeSlice_spec {P : TreeSchedule}
    {w totalBits cap clmulBase scratchBase n_clmul nodeBitOff ℓ : ℕ}
    {e : RouteNodeSliceEnv} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (he : ItemBufValid w totalBits cap e.route.buf s₀)
    (hce : BucketCntValid w totalBits e.route.cnt s₀)
    (hsb : e.route.cnt.streamBase = e.route.buf.streamBase)
    (hr : SeedEvalReady P w totalBits e.route.buf.streamBase clmulBase scratchBase n_clmul s₀)
    (hdisj_cl : Disjoint (Set.Ico e.route.buf.streamBase
        (e.route.buf.streamBase + packedWords totalBits 1 w))
      (Set.Ico clmulBase (clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (h1 : 1 ≤ ℓ) (hℓ : ℓ < P.depth)
    (hlo_len : e.route.lo + e.route.len ≤ cap) (hlen_c : e.route.len < 2 ^ e.route.cnt.cntBits)
    (hpb1 : 1 ≤ e.ptrBits) (hpbw : e.ptrBits ≤ w) (hlen_p : e.route.len ≤ 2 ^ e.ptrBits)
    (htbd : e.tgtBitOff + e.route.len * e.ptrBits ≤ totalBits)
    (hilo : e.route.isLvlOne = if ℓ = 1 then 1 else 0) (hrem_w : e.route.remPrev < w)
    (hbb_eq : e.route.branchBits = P.branchBits ℓ)
    (hmb_eq : e.route.maskBranch = 2 ^ e.route.branchBits - 1)
    (hnb_eq : e.route.cnt.numBuckets = 2 ^ e.route.branchBits)
    (hids_eq : e.route.idBitsSucc = P.idBits (ℓ + 1))
    (hmids_eq : e.route.maskIdSucc = 2 ^ e.route.idBitsSucc - 1)
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (hdisj_si : nodeBitOff + P.nodeHashSeedBits ℓ ≤ itemSlotBitOff e.route.buf e.route.lo ∨
      itemSlotBitOff e.route.buf (e.route.lo + e.route.len) ≤ nodeBitOff)
    (hdisj_sc : nodeBitOff + P.nodeHashSeedBits ℓ ≤ e.route.cnt.cntBitOff ∨
      e.route.cnt.cntBitOff + e.route.cnt.numBuckets * e.route.cnt.cntBits ≤ nodeBitOff)
    (hdisj_ic : itemSlotBitOff e.route.buf (e.route.lo + e.route.len) ≤ e.route.cnt.cntBitOff ∨
      e.route.cnt.cntBitOff + e.route.cnt.numBuckets * e.route.cnt.cntBits ≤
        itemSlotBitOff e.route.buf e.route.lo)
    (hdisj_it : itemSlotBitOff e.route.buf (e.route.lo + e.route.len) ≤ e.tgtBitOff ∨
      e.tgtBitOff + e.route.len * e.ptrBits ≤ itemSlotBitOff e.route.buf e.route.lo)
    (hdisj_tc : e.tgtBitOff + e.route.len * e.ptrBits ≤ e.route.cnt.cntBitOff ∨
      e.route.cnt.cntBitOff + e.route.cnt.numBuckets * e.route.cnt.cntBits ≤ e.tgtBitOff)
    (htp_eq : e.route.tp = mkIdTriParams P ℓ w e.route.buf.streamBase nodeBitOff
      clmulBase scratchBase n_clmul)
    (hrp_eq : e.route.rp = mkRouterEvalParams P ℓ w e.route.buf.streamBase
      (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
      clmulBase scratchBase n_clmul)
    (hb_fb : e.route.baseChild + 2 ^ P.branchBits ℓ ≤ 2 ^ e.route.buf.fieldBits)
    (hids_fb : P.idBits (ℓ + 1) ≤ e.route.buf.fieldBits)
    (hrem_fb : P.remBits ℓ ≤ e.route.buf.fieldBits)
    (hx_rep : ∀ i : Fin e.route.len,
      let t := readItemTuple e.route.buf s₀.mem (e.route.lo + i.val)
      t.f0 < 2 ^ P.idBits ℓ ∧ t.f1 < P.idCompRightUniv ℓ ∧
      (ℓ = 1 ∨ t.f2 * 2 ^ e.route.remPrev + t.f1 < 2 ^ e.route.buf.fieldBits)) :
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)
    let idS := extractIdSeed P ℓ e.route.buf.streamBase nodeBitOff n_clmul w s₀.mem
    let rS := extractRouterSeed P ℓ e.route.buf.streamBase (nodeBitOff + idB) n_clmul w s₀.mem
    let idVal : Fin e.route.len → ℕ := fun i =>
      let t := readItemTuple e.route.buf s₀.mem (e.route.lo + i.val)
      (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
        idS (⟨t.f0, (hx_rep i).1⟩, ⟨t.f1, (hx_rep i).2.1⟩)).val
    let hiB : Fin e.route.len → ℕ := fun i => idVal i / 2 ^ P.branchBits ℓ
    let bkt : Fin e.route.len → Fin e.route.cnt.numBuckets := fun i =>
      ⟨(idVal i % 2 ^ P.branchBits ℓ) ^^^
        (P.routerRound ℓ rS ⟨hiB i, by
          have hsL := P.idBits_step_le ℓ h1 hℓ
          have hru : P.routerRightUniv ℓ = 2 ^ (P.idBits ℓ - P.branchBits ℓ) := by
            dsimp only [TreeSchedule.routerRightUniv]
            rw [ite_eq_right (by omega)]
          rw [hru]
          exact Nat.div_lt_of_lt_mul (by
            rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
            exact (FeistelPerm.idCompressorHead _ _ _ _).isLt)⟩).val,
        by
          rw [hnb_eq, hbb_eq]
          exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (Fin.isLt _)⟩
    let S := triScratchSet w e.route.tp ∪ routerScratchSet w e.route.rp ∪
      Set.Ico e.route.buf.streamBase (e.route.buf.streamBase + packedWords totalBits 1 w)
    RouteNodeSlicePre w e s₀ ∧
    Memory.FramedTriple w s₀ (routeNodeSliceGenProg e)
      (10 * e.route.cnt.numBuckets +
        e.route.len * (idCompressorCostBound P ℓ n_clmul +
          routerRoundCostBound P ℓ n_clmul + 176)) S fun _ s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      SeedEvalReady P w totalBits e.route.buf.streamBase clmulBase scratchBase n_clmul s' ∧
      (∀ i : Fin e.route.len,
        let t₀ := readItemTuple e.route.buf s₀.mem (e.route.lo + i.val)
        let qCur := if ℓ = 1 then t₀.f1 else t₀.f2 * 2 ^ e.route.remPrev + t₀.f1
        readItemTuple e.route.buf s'.mem (e.route.lo + (bucketRankPerm bkt i).val) =
          { t₀ with
            f0 := hiB i % 2 ^ P.idBits (ℓ + 1), f1 := hiB i / 2 ^ P.idBits (ℓ + 1),
            f2 := qCur, f3 := e.route.baseChild + (bkt i).val }) ∧
      (∀ off width, off < totalBits →
        (off + width ≤ itemSlotBitOff e.route.buf e.route.lo ∨
          itemSlotBitOff e.route.buf (e.route.lo + e.route.len) ≤ off) →
        (off + width ≤ e.route.cnt.cntBitOff ∨
          e.route.cnt.cntBitOff + e.route.cnt.numBuckets * e.route.cnt.cntBits ≤ off) →
        (off + width ≤ e.tgtBitOff ∨ e.tgtBitOff + e.route.len * e.ptrBits ≤ off) →
        readBitsAt e.route.buf.streamBase off width w s'.mem =
          readBitsAt e.route.buf.streamBase off width w s₀.mem) := by
  intro idB idS rS idVal hiB bkt S
  obtain ⟨hz_pre, hz_ft⟩ := zeroBucketLoop_spec hce hwf₀
  obtain ⟨_, s₁, -, hs₁, hz_eq, hz_mod, hz_fr, hz_wf, hz_zero, hz_bits⟩ := hz_ft.exists_eq
  obtain ⟨hid_eq1, hr_eq1⟩ := routeSeeds_eq_of_disj hr h1 hℓ hseed_bd fun pos _ _ =>
    hsb ▸ hz_bits pos 1 (hdisj_sc.elim (fun ha => Or.inl (by omega)) (fun hb => Or.inr (by omega)))
  have htup1 := readItemTuple_eq_of_region_disj he.1 he.2.2.2.1 hdisj_ic
    (fun off width h => hsb ▸ hz_bits off width h)
  obtain ⟨hr_pre, hr_ft⟩ := routeItemsLoop_spec hz_wf (itemBufValid_of_fr he hz_fr)
    (bucketCntValid_of_fr hce hz_fr) hsb (hr.congr_outside hz_fr.symm.le fun a h1' h2' =>
      hz_mod.2 a (lt_of_lt_of_le (by omega) hr.hfr_cl)
        (hsb ▸ Set.disjoint_right.mp hdisj_cl ⟨h1', h2'⟩))
    hdisj_cl h1 hℓ hlo_len hlen_c hilo hrem_w hbb_eq hmb_eq hnb_eq hids_eq hmids_eq hseed_bd
    hdisj_si hdisj_sc hdisj_ic htp_eq hrp_eq (fun b => hz_zero b.val b.isLt) hb_fb hids_fb
    hrem_fb fun i => htup1 i ▸ hx_rep i
  obtain ⟨_, s₂, -, hs₂, hr_eq, -, hr_fr, hr_wf, hr_rdy, hr_tup, hr_cnt, hr_disj⟩ := hr_ft.exists_eq
  obtain ⟨hp_pre, hp_ft⟩ := prefixSumLoop_spec (bucketCntValid_of_fr hce (hr_fr.trans hz_fr))
    hr_wf (bucketCount bkt) (fun b => by simpa only [hid_eq1, hr_eq1, htup1] using hr_cnt b)
    ((sum_bucketCount_eq bkt).symm ▸ hlen_c)
  obtain ⟨_, s₃, -, hs₃, hp_eq, hp_mod, hp_fr, hp_wf, hp_pref, hp_disj⟩ := hp_ft.exists_eq
  have htup3 := readItemTuple_eq_of_region_disj he.1 he.2.2.2.1 hdisj_ic
    (fun off width h => hsb ▸ hp_disj off width h)
  have hr_tup' (i : Fin e.route.len) :=
    (htup3 i).trans (by simpa only [hid_eq1, hr_eq1, htup1] using hr_tup i)
  obtain ⟨hb_pre, hb_ft⟩ := buildTgtPermLoop_spec (e := ⟨e.route.buf, e.route.cnt, e.route.lo,
      e.route.len, e.route.baseChild, e.tgtBitOff, e.ptrBits⟩)
    (itemBufValid_of_fr he (hp_fr.trans (hr_fr.trans hz_fr)))
    (bucketCntValid_of_fr hce (hp_fr.trans (hr_fr.trans hz_fr))) hp_wf hsb hlo_len hpb1 hpbw
    htbd hdisj_it hdisj_ic hdisj_tc hlen_c hlen_p bkt (fun i => by
      have h3 := congrArg ItemTuple.f3 (hr_tup' i)
      dsimp only [readItemTuple] at h3
      exact he.1 ▸ h3) hp_pref
  obtain ⟨_, s₄, -, hs₄, hb_eq, hb_mod, hb_fr, hb_wf, hb_tgt, hb_disj⟩ := hb_ft.exists_eq
  obtain ⟨hc_pre, hc_ft⟩ := cyclePermItemsGenProg_framedTriple
    (e := ⟨e.route.buf, e.tgtBitOff, e.ptrBits, e.route.lo, e.route.len⟩)
    (itemBufValid_of_fr he (hb_fr.trans (hp_fr.trans (hr_fr.trans hz_fr)))) hb_wf hlo_len
    hpb1 hpbw htbd hdisj_it.symm (bucketRankPerm bkt) hb_tgt
  obtain ⟨⟨⟩, s₅, -, -, hc_eq, hc_mod, hfr', hwf', hperm', hdisj'⟩ := hc_ft.exists_eq
  have htup4 := readItemTuple_eq_of_two_regions_disj he.1 he.2.2.2.1 hdisj_it hdisj_ic hb_disj
  subst s₁ s₂ s₃ s₄
  refine ⟨⟨hz_pre, hr_pre, hp_pre, hb_pre, hc_pre⟩, ?_⟩
  have hSubS : Set.Ico e.route.cnt.streamBase
      (e.route.cnt.streamBase + packedWords totalBits 1 w) ⊆ S := by
    rw [hsb]
    exact Set.subset_union_right
  unfold routeNodeSliceGenProg
  refine Memory.FramedTriple.mono
    (c := 4 * e.route.cnt.numBuckets + (e.route.len * (idCompressorCostBound P ℓ n_clmul +
      routerRoundCostBound P ℓ n_clmul + 34) + (6 * e.route.cnt.numBuckets +
      (12 * e.route.len + 130 * e.route.len)))) ?_ (le_of_eq (by ring)) fun _ _ h => h
  refine hz_eq.call_eq hSubS (hr_eq.call_eq Set.Subset.rfl
    (hp_eq.call_eq hSubS (hb_eq.call_eq Set.subset_union_right ?_)))
  exact (hc_eq.frame_mono (S' := S) Set.subset_union_right).mono le_rfl
    fun _ s' ⟨_, hs5⟩ => hs5 ▸
      ⟨hfr'.trans (hb_fr.trans (hp_fr.trans (hr_fr.trans hz_fr))), hwf',
        routeNodeSlice_post_rdy hr_rdy hp_mod hp_fr hb_mod hb_fr hc_mod hfr'
          (hsb ▸ hdisj_cl) hdisj_cl hdisj_cl,
        fun i => (hperm' i).trans ((htup4 i).trans (hr_tup' i)),
        fun off width htb hsi hsc hst' => by
          rw [hdisj' off width hsi, hb_disj off width hst' hsc, ← hsb, hp_disj off width hsc,
            hsb, hr_disj off width htb hsi hsc, ← hsb, hz_bits off width hsc]⟩

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witness -/

private def routeTestSched : TreeSchedule :=
  { univ := 8, valBound := 2, cap := 8, depth := 2, branchBits := fun _ => 1,
    nFloor := fun | 0 => 8 | 1 => 4 | _ => 2, delta := fun _ => 1,
    idBits := fun | 1 => 4 | _ => 2, quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := by decide, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := by decide, nFloor_zero := rfl, inner_cap_le := fun _ _ _ => by omega,
    root_cap_le := by decide, univ_le_padded := by decide, branchBits_pos := fun _ _ => le_rfl,
    nFloor_pos := fun ℓ _ => by match ℓ with | 0 | 1 => decide | _ + 2 => exact Nat.le_succ 1,
    delta_lt_nFloor := fun ℓ _ _ => by match ℓ with | 0 | 1 | 2 => decide | _ + 3 => omega,
    nFloor_step_le := fun ℓ _ => by match ℓ with | 0 | 1 => decide | _ + 2 => omega,
    idBits_step_le := fun ℓ _ _ => by match ℓ with | 0 => omega | 1 => decide | _ + 2 => omega,
    nHigh_le_two_pow_idBits := fun ℓ _ _ => by
      match ℓ with | 0 => omega | 1 | 2 => decide | _ + 3 => omega }

private theorem routeTest_trinomialStep_le (U M : ℕ) (hU : U ≤ 32) (hM : M ≤ 4) :
    2 * 3 ^ trinomialStep U M ≤ 15 := by
  have hclog : Nat.clog 2 (max U 2) ≤ 5 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  have htarg : trinomialTargetBits U M ≤ 5 := max_le hclog (by omega)
  exact (two_mul_three_pow_trinomialStepAux_le _).trans (by omega)

private theorem routeTestSched_ready {s₀ : Memory.State} (hfr₀ : s₀.frontier = 1024)
    (htab₀ : ClmulTabRep 0 (clmulChunkBits 1) 64 s₀.mem) :
    SeedEvalReady routeTestSched 64 4096 512 0 256 1 s₀ := by
  have hsafe {U M : ℕ} (hU : U ≤ 32) (hM : M ≤ 4) : ScratchSafeAt 64 4096 512 0 256 1
      (effHalfLimbs 1 (trinomialStep U M)) (effChunkBits 1 (trinomialStep U M)) s₀ := by
    have hdeg := routeTest_trinomialStep_le U M hU hM
    have hmul := effHalfLimbs_mul_effChunkBits 1 (trinomialStep U M)
    have hcp := effChunkBits_pos 1 (trinomialStep U M)
    have hle := Nat.le_mul_of_pos_right (effHalfLimbs 1 (trinomialStep U M)) hcp
    have hp : packedWords (6 * effHalfLimbs 1 (trinomialStep U M))
        (effChunkBits 1 (trinomialStep U M)) 64 ≤ 256 := by
      unfold packedWords
      rw [Nat.mul_assoc, hmul]
      have hdiv : (6 * 3 ^ trinomialStep U M + 64 - 1) / 64 ≤ 254 :=
        Nat.div_le_of_le_mul (by omega)
      exact Nat.add_le_add_right hdiv 2
    exact ⟨(Nat.mul_le_mul_left 6 (by omega : effHalfLimbs 1 (trinomialStep U M) ≤ 9)).trans_lt
        (by decide),
      hfr₀ ▸ (Nat.add_le_add_left hp 256).trans (by decide),
      Or.inl (by decide), Or.inr ((Nat.add_le_add_left hp 256).trans (by decide))⟩
  exact
    { h2bTri_lt := by decide, htab := htab₀, hfit_tb := by decide,
      hfr_st := hfr₀ ▸ by decide, hfr_cl := hfr₀ ▸ by decide, hid1_lt := by decide,
      hnumNodes_fit := by decide,
      hid_tri_ready := fun ℓ _ hℓ => by
        dsimp only [TreeSchedule.idCompRightUniv, routeTestSched] at hℓ ⊢
        rcases ℓ with _ | _ | _ | _ <;> first | omega | exact hsafe (by decide) (by decide)
      hrouter_tri_ready := fun ℓ hℓ _ => by
        dsimp only [TreeSchedule.routerRightUniv, routeTestSched] at hℓ ⊢
        rcases ℓ with _ | _ | _ | _ <;> first | exact hsafe (by decide) (by decide) | omega }

private theorem routeTestSched_nodeHashSeedBits_le :
    128 + routeTestSched.nodeHashSeedBits 1 ≤ 4096 := by
  have hnt : ¬FeistelPerm.childRouterThreshold routeTestSched.epsInv routeTestSched.alphaInv ≤
      routeTestSched.nLow 1 := fun hle => by
    have hn : routeTestSched.nLow 1 < 2 ^ 2 := by decide
    rw [FeistelPerm.childRouterThreshold_eq] at hle
    have hD : 4 ≤ 4 * (2 * FeistelPerm.childRouterChars routeTestSched.epsInv *
        FeistelPerm.childRouterRep routeTestSched.epsInv routeTestSched.alphaInv + 1) ^ 2 :=
      Nat.le_mul_of_pos_right 4 (Nat.pow_pos (Nat.succ_pos _))
    have hA : 1 ≤ FeistelPerm.childRouterChars routeTestSched.epsInv *
        max routeTestSched.alphaInv 1 := by
      rw [FeistelPerm.childRouterChars_eq]
      decide
    refine absurd (lt_of_lt_of_le hn (le_trans ?_ hle)) (lt_irrefl _)
    exact Nat.pow_le_pow_right Nat.two_pos
      ((((by decide : 2 ≤ 4).trans hD).trans (le_max_right _ _)).trans
        (Nat.le_mul_of_pos_left _ hA))
  have hhi : FeistelPerm.childRouterHalfInd (routeTestSched.nHigh 1) ≤ 13 := by
    have hlog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (by decide : max (routeTestSched.nHigh 1) 2 ≤ 2 ^ 3)
    rw [FeistelPerm.childRouterHalfInd_eq]
    omega
  have h1 := routeTest_trinomialStep_le (routeTestSched.idCompRightUniv 1)
    (routeTestSched.idBits 1) (by decide) (by decide)
  have h2 := routeTest_trinomialStep_le (routeTestSched.routerRightUniv 1)
    (routeTestSched.branchBits 1) (by decide) (by decide)
  dsimp only [TreeSchedule.nodeHashSeedBits, TreeSchedule.routerSeedBits]
  rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right hnt,
    FeistelPerm.idCompressorSeedBits_eq]
  dsimp only [trinomialDeg]
  have hrt_le := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hhi) h2).trans
    (by decide : 2 * 13 * 15 ≤ 390)
  omega

private example : ∃ (e : RouteNodeSliceEnv) (s₀ s₁ : Memory.State),
    ItemBufValid 64 4096 2 e.route.buf s₀ ∧
    BucketCntValid 64 4096 e.route.cnt s₀ ∧
    RouteNodeSlicePre 64 e s₀ ∧
    s₁ = (Memory.spec 0).clientState s₀ (routeNodeSliceGenProg e) ∧
    s₁.frontier = s₀.frontier := by
  have hcl_ft := initClmulTabGenProg_framedTriple (w := 64) (clmulBase := 0) (b_tri := 1)
    (s₀ := ⟨fun _ => 0, 1024⟩) ⟨by decide, fun _ => Nat.two_pow_pos 64⟩ (by decide)
  obtain ⟨_, s₀, -, hs₀, -, hmod₀, hfr₀, hwf₀, htab₀⟩ := hcl_ft.exists_eq
  have hrdy := routeTestSched_ready hfr₀ htab₀
  let buf : ItemBufEnv := ⟨64, 512, 0, 4, 25⟩
  let cnt : BucketCntEnv := ⟨64, 512, 64, 2, 2⟩
  let idB := FeistelPerm.idCompressorSeedBits (routeTestSched.idBits 1)
    (routeTestSched.idCompRightUniv 1)
  let route : RouteItemsEnv := ⟨buf, cnt, 0, 2, 1, 0, 0, 1, 1, 2, 3,
    mkIdTriParams routeTestSched 1 64 512 128 0 256 1,
    mkRouterEvalParams routeTestSched 1 64 512 (128 + idB) 0 256 1⟩
  let e : RouteNodeSliceEnv := ⟨route, 80, 2⟩
  have he : ItemBufValid 64 4096 2 e.route.buf s₀ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, hfr₀ ▸ by decide⟩
  have hce : BucketCntValid 64 4096 e.route.cnt s₀ :=
    ⟨rfl, by decide, by decide, by decide, by decide, hfr₀ ▸ by decide⟩
  have hx_rep : ∀ i : Fin e.route.len,
      let t := readItemTuple e.route.buf s₀.mem (e.route.lo + i.val)
      t.f0 < 2 ^ routeTestSched.idBits 1 ∧ t.f1 < routeTestSched.idCompRightUniv 1 ∧
      (1 = 1 ∨ t.f2 * 2 ^ e.route.remPrev + t.f1 < 2 ^ e.route.buf.fieldBits) := fun i => by
    have hi : i.val < 2 := i.isLt
    have hmem0 : ∀ a, 512 ≤ a → a < 1024 → s₀.mem a = 0 := fun a ha hlt =>
      hmod₀.2 a hlt fun hmem => absurd hmem.2 (not_lt_of_ge ((by decide : packedWords 4 2 64 ≤
        512).trans ha))
    have hrd : ∀ pos < 60, readBitsAt 512 pos 4 64 s₀.mem = 0 := fun pos _ => by
      unfold readBitsAt readBitSlice
      rw [hmem0 _ (by omega) (by omega), hmem0 _ (by omega) (by omega)]
      simp only [Nat.zero_shiftRight, Nat.zero_shiftLeft, Nat.zero_and, Nat.xor_self]
    dsimp only [readItemTuple, itemSlotBitOff, e, route, buf]
    rw [hrd _ (by omega), hrd _ (by omega)]
    refine ⟨by decide, by decide, Or.inl rfl⟩
  obtain ⟨hpre, hft⟩ := routeNodeSlice_spec hwf₀ he hce rfl hrdy
    (Set.Ico_disjoint_Ico.mpr (by decide)) le_rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) rfl rfl rfl rfl rfl
    routeTestSched_nodeHashSeedBits_le (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) rfl rfl (by decide)
    (by decide) (by decide) hx_rep
  obtain ⟨_, s₁, -, hs₁, -, -, hfr₁, -, -, -, -⟩ := hft.exists_eq
  exact ⟨e, s₀, s₁, he, hce, hpre, hs₁.symm, hfr₁⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

end
