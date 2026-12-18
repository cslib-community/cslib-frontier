/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Linear-Time Two-Pointer Conflict-Pointer Merge Builder (`buildNextPrevMergeProg`)

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5](https://arxiv.org/html/2310.20536v1#S5)). Provides the linear-time
two-pointer merge pass constructing forward and backward conflict pointers `next[0 .. len - 1]` and
`prev[0 .. len - 1]` from two strictly key-sorted `(key, idx)` arrays in `cost ≤ 40 * e.len`
memory operations (`O(memoryCost + 1)` native Word-RAM instructions, `¬ReadsWidth`):

1. **Initialization (`zeroBucketLoopProg`)**: reuses `SeedSampleBase.zeroBucketLoopProg` twice to
   zero `next[0 .. len - 1]` and `prev[0 .. len - 1]` (`4 * e.len` memory operations each).
2. **Two-pointer merge (`buildNextPrevMergeProg`)**: scans `oldSorted` and `newSorted` in lockstep
   over `2 * e.len` flat iterations (`16` memory operations per step), setting `next[i] = j + 1` and
   `prev[j] = i + 1` whenever `newSorted` entry `(k, i)` matches `oldSorted` entry `(k, j)`
   (leaving unmatched entries at `0`), certified with `realizes_buildNextPrevMerge`
   (`Realizes .exact`, `work = 0`) and `buildNextPrevMerge_spec` (`Memory.FramedTriple`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.NextPrevMergeEnv`,
  `encNextPrevMergeEnv`: `10`-word parameter record and `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.readMergeKey`,
  `readMergeIdx`, `readMergeNext`, `readMergePrev`: pure bitstream readers for packed sorted-pair
  and pointer arrays.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.NextPrevMergeLayout`,
  `NextPrevMergePre`, `buildNextPrevMergeProg`: layout invariant, safety domain, and parameter-free
  linear-time merge builder.

## Main results

* `realizes_buildNextPrevMerge`: parameter-free `Realizes .exact` (`work = 0`) certificate for
  `buildNextPrevMergeProg`.
* `buildNextPrevMerge_spec`: `Memory.FramedTriple` functional specification
  (`cost ≤ 40 * e.len`) confined to
  `[e.streamBase, e.streamBase + packedWords totalBits 1 w)`, preserving all bitstream slices
  disjoint from `next` and `prev`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase

/-! ## Section 1: Parameter Record, Readers, Layout, and Merge Programs -/

/-- Runtime descriptor for `buildNextPrevMergeProg`, constructing `next` and `prev` from two
key-sorted `(key, idx)` pair arrays formatted with stride `keyBits + idxBits`. -/
structure NextPrevMergeEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Number of entries in each sorted-pair and pointer array (`0 .. len - 1`). -/
  len : ℕ
  /-- Bit width of each comparison key in `oldSorted` and `newSorted`. -/
  keyBits : ℕ
  /-- Bit width of each index payload in `oldSorted` and `newSorted`. -/
  idxBits : ℕ
  /-- Bit width of each output pointer in `next` and `prev`. -/
  ptrBits : ℕ
  /-- Bit offset of the key-sorted old `(key, oldIdx)` pair array. -/
  oldSortBitOff : ℕ
  /-- Bit offset of the key-sorted new `(key, newIdx)` pair array. -/
  newSortBitOff : ℕ
  /-- Bit offset of the `len`-entry `next` pointer array. -/
  nextBitOff : ℕ
  /-- Bit offset of the `len`-entry `prev` pointer array. -/
  prevBitOff : ℕ
  deriving DecidableEq

/-- Faithful `10`-word register encoding of `NextPrevMergeEnv`. -/
@[expose] def encNextPrevMergeEnv : NextPrevMergeEnv ↪ (Fin 10 → ℕ) where
  toFun e
    | ⟨0, _⟩ => e.w
    | ⟨1, _⟩ => e.streamBase
    | ⟨2, _⟩ => e.len
    | ⟨3, _⟩ => e.keyBits
    | ⟨4, _⟩ => e.idxBits
    | ⟨5, _⟩ => e.ptrBits
    | ⟨6, _⟩ => e.oldSortBitOff
    | ⟨7, _⟩ => e.newSortBitOff
    | ⟨8, _⟩ => e.nextBitOff
    | ⟨9, _⟩ => e.prevBitOff
  inj' a b h := by
    rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
    have h0 : a0 = b0 := congrFun h ⟨0, by decide⟩
    have h1 : a1 = b1 := congrFun h ⟨1, by decide⟩
    have h2 : a2 = b2 := congrFun h ⟨2, by decide⟩
    have h3 : a3 = b3 := congrFun h ⟨3, by decide⟩
    have h4 : a4 = b4 := congrFun h ⟨4, by decide⟩
    have h5 : a5 = b5 := congrFun h ⟨5, by decide⟩
    have h6 : a6 = b6 := congrFun h ⟨6, by decide⟩
    have h7 : a7 = b7 := congrFun h ⟨7, by decide⟩
    have h8 : a8 = b8 := congrFun h ⟨8, by decide⟩
    have h9 : a9 = b9 := congrFun h ⟨9, by decide⟩
    subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    rfl

instance : WordEncoding NextPrevMergeEnv := ⟨10, encNextPrevMergeEnv⟩

/-- Pure reader for the key component of the `i`-th entry in a `(keyBits, idxBits)` pair array. -/
@[expose] def readMergeKey (e : NextPrevMergeEnv) (off i : ℕ) (mem : ℕ → ℕ) : ℕ :=
  readBitsAt e.streamBase (off + i * (e.keyBits + e.idxBits)) e.keyBits e.w mem

/-- Pure reader for the index payload of the `i`-th entry in a `(keyBits, idxBits)` pair array. -/
@[expose] def readMergeIdx (e : NextPrevMergeEnv) (off i : ℕ) (mem : ℕ → ℕ) : ℕ :=
  readBitsAt e.streamBase (off + i * (e.keyBits + e.idxBits) + e.keyBits) e.idxBits e.w mem

/-- Pure reader for `next[i]` relative to `NextPrevMergeEnv`. -/
@[expose] def readMergeNext (e : NextPrevMergeEnv) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  readBitsAt e.streamBase (e.nextBitOff + i * e.ptrBits) e.ptrBits e.w mem

/-- Pure reader for `prev[i]` relative to `NextPrevMergeEnv`. -/
@[expose] def readMergePrev (e : NextPrevMergeEnv) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  readBitsAt e.streamBase (e.prevBitOff + i * e.ptrBits) e.ptrBits e.w mem

/-- Layout and pairwise slice-disjointness precondition for `NextPrevMergeEnv` inside bitstream
`[0, totalBits)`. -/
structure NextPrevMergeLayout (w totalBits : ℕ) (e : NextPrevMergeEnv) (s : Memory.State) :
    Prop where
  /-- Environment word width matches `w`. -/
  w_eq : e.w = w
  /-- Key width fits in one machine word. -/
  keyBits_le : e.keyBits ≤ w
  /-- Index width is at least `1` bit. -/
  idxBits_pos : 1 ≤ e.idxBits
  /-- Index width fits in one machine word. -/
  idxBits_le : e.idxBits ≤ w
  /-- Output pointer width is at least `1` bit. -/
  ptrBits_pos : 1 ≤ e.ptrBits
  /-- Output pointer width fits in one machine word. -/
  ptrBits_le : e.ptrBits ≤ w
  /-- Every `1`-based pointer `j + 1 ≤ len` fits in `ptrBits` bits. -/
  len_lt_pow : e.len < 2 ^ e.ptrBits
  /-- Sorted old-pair slice lies within `[0, totalBits)`. -/
  oldSort_le : e.oldSortBitOff + e.len * (e.keyBits + e.idxBits) ≤ totalBits
  /-- Sorted new-pair slice lies within `[0, totalBits)`. -/
  newSort_le : e.newSortBitOff + e.len * (e.keyBits + e.idxBits) ≤ totalBits
  /-- `next` pointer slice lies within `[0, totalBits)`. -/
  next_le : e.nextBitOff + e.len * e.ptrBits ≤ totalBits
  /-- `prev` pointer slice lies within `[0, totalBits)`. -/
  prev_le : e.prevBitOff + e.len * e.ptrBits ≤ totalBits
  /-- `next` array is disjoint from `oldSorted`. -/
  next_disj_old : e.nextBitOff + e.len * e.ptrBits ≤ e.oldSortBitOff ∨
    e.oldSortBitOff + e.len * (e.keyBits + e.idxBits) ≤ e.nextBitOff
  /-- `next` array is disjoint from `newSorted`. -/
  next_disj_new : e.nextBitOff + e.len * e.ptrBits ≤ e.newSortBitOff ∨
    e.newSortBitOff + e.len * (e.keyBits + e.idxBits) ≤ e.nextBitOff
  /-- `prev` array is disjoint from `oldSorted`. -/
  prev_disj_old : e.prevBitOff + e.len * e.ptrBits ≤ e.oldSortBitOff ∨
    e.oldSortBitOff + e.len * (e.keyBits + e.idxBits) ≤ e.prevBitOff
  /-- `prev` array is disjoint from `newSorted`. -/
  prev_disj_new : e.prevBitOff + e.len * e.ptrBits ≤ e.newSortBitOff ∨
    e.newSortBitOff + e.len * (e.keyBits + e.idxBits) ≤ e.prevBitOff
  /-- `next` and `prev` arrays are mutually disjoint. -/
  next_disj_prev : e.nextBitOff + e.len * e.ptrBits ≤ e.prevBitOff ∨
    e.prevBitOff + e.len * e.ptrBits ≤ e.nextBitOff
  /-- Bitstream bit length fits in a machine word. -/
  fit_totalBits : Fits w totalBits
  /-- Padded bitstream block lies below the memory frontier. -/
  streamEnd_le_frontier : e.streamBase + packedWords totalBits 1 w ≤ s.frontier

private abbrev mergeFramePred (e : NextPrevMergeEnv) (off width : ℕ) : Prop :=
  (off + width ≤ e.nextBitOff ∨ e.nextBitOff + e.len * e.ptrBits ≤ off) ∧
  (off + width ≤ e.prevBitOff ∨ e.prevBitOff + e.len * e.ptrBits ≤ off)

private def NextPrevMergeEnv.cNext (e : NextPrevMergeEnv) : BucketCntEnv :=
  ⟨e.w, e.streamBase, e.nextBitOff, e.ptrBits, e.len⟩

private def NextPrevMergeEnv.cPrev (e : NextPrevMergeEnv) : BucketCntEnv :=
  ⟨e.w, e.streamBase, e.prevBitOff, e.ptrBits, e.len⟩

private theorem NextPrevMergeLayout.cNext_valid {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {s : Memory.State} (hl : NextPrevMergeLayout w totalBits e s) :
    BucketCntValid w totalBits e.cNext s :=
  ⟨hl.w_eq, hl.ptrBits_pos, hl.ptrBits_le, hl.fit_totalBits, hl.next_le,
    hl.streamEnd_le_frontier⟩

private theorem NextPrevMergeLayout.cPrev_valid {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {s : Memory.State} (hl : NextPrevMergeLayout w totalBits e s) :
    BucketCntValid w totalBits e.cPrev s :=
  ⟨hl.w_eq, hl.ptrBits_pos, hl.ptrBits_le, hl.fit_totalBits, hl.prev_le,
    hl.streamEnd_le_frontier⟩

private theorem NextPrevMergeLayout.fit_two_len {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {s : Memory.State} (hl : NextPrevMergeLayout w totalBits e s) :
    Fits w (2 * e.len) := by
  have hlen : e.len ≤ e.len * e.ptrBits := Nat.le_mul_of_pos_right _ hl.ptrBits_pos
  have h2 : 2 * (e.len * e.ptrBits) ≤ totalBits := by
    rcases hl.next_disj_prev with h | h
    · have := hl.prev_le
      omega
    · have := hl.next_le
      omega
  exact hl.fit_totalBits.of_le (by omega)

private theorem NextPrevMergeLayout.two_le_w {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {s : Memory.State} (hl : NextPrevMergeLayout w totalBits e s)
    (hwf : Memory.WellFormed w s) : 2 ≤ w := by
  have hlt : 2 < 2 ^ w :=
    lt_of_le_of_lt ((Nat.le_add_left 2 _).trans
      ((Nat.le_add_left _ e.streamBase).trans hl.streamEnd_le_frontier)) hwf.frontier_fits
  by_contra hlt2
  have hle1 : w ≤ 1 := by omega
  have := (Nat.pow_le_pow_right Nat.two_pos hle1).trans_eq (by decide : 2 ^ 1 = 2)
  omega

private theorem NextPrevMergeLayout.step_bounds {w totalBits po pn j i : ℕ}
    {e : NextPrevMergeEnv} {s : Memory.State} (hl : NextPrevMergeLayout w totalBits e s)
    (hwf : Memory.WellFormed w s) (hpo : po < e.len) (hpn : pn < e.len)
    (hj : j < e.len) (hi : i < e.len) :
    let stride := e.keyBits + e.idxBits
    e.oldSortBitOff + po * stride < totalBits ∧
    e.newSortBitOff + pn * stride < totalBits ∧
    e.oldSortBitOff + po * stride + e.keyBits < totalBits ∧
    e.newSortBitOff + pn * stride + e.keyBits < totalBits ∧
    e.nextBitOff + i * e.ptrBits < totalBits ∧
    e.prevBitOff + j * e.ptrBits < totalBits ∧
    0 < totalBits ∧ 0 < w ∧ 2 ≤ w ∧
    Fits w (e.oldSortBitOff + po * stride) ∧ Fits w (e.newSortBitOff + pn * stride) ∧
    Fits w (e.oldSortBitOff + po * stride + e.keyBits) ∧
    Fits w (e.newSortBitOff + pn * stride + e.keyBits) ∧
    Fits w (e.nextBitOff + i * e.ptrBits) ∧ Fits w (e.prevBitOff + j * e.ptrBits) ∧
    Fits w (j + 1) ∧ Fits w (i + 1) ∧ Fits w (po + 1) ∧ Fits w (pn + 1) := by
  have hw := pos_of_packedWords_le hwf hl.streamEnd_le_frontier
  have hw2 := hl.two_le_w hwf
  have hftb := hl.fit_totalBits
  have hftwo := hl.fit_two_len
  have h1 := hl.idxBits_pos
  have h2 := hl.ptrBits_pos
  have h3 := hl.oldSort_le
  have h4 := hl.newSort_le
  have h5 := hl.next_le
  have h6 := hl.prev_le
  have hko : e.oldSortBitOff + po * (e.keyBits + e.idxBits) + e.keyBits < totalBits := by
    stride_omega
  have hkn : e.newSortBitOff + pn * (e.keyBits + e.idxBits) + e.keyBits < totalBits := by
    stride_omega
  have hnx : e.nextBitOff + i * e.ptrBits < totalBits := by stride_omega
  have hpr : e.prevBitOff + j * e.ptrBits < totalBits := by stride_omega
  exact ⟨by omega, by omega, hko, hkn, hnx, hpr, by omega, hw, hw2, by fits, by fits, by fits,
    by fits, by fits, by fits, by fits, by fits, by fits, by fits⟩

private def mergeNextPrevStepProg : NextPrevMergeEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (e, st) =>
    if st.1 < e.len then
      if st.2 < e.len then do
        let stride := e.keyBits + e.idxBits
        let ko ← readBitsAtGenProg
          ⟨e.streamBase, e.oldSortBitOff + st.1 * stride, e.keyBits, e.w⟩
        let kn ← readBitsAtGenProg
          ⟨e.streamBase, e.newSortBitOff + st.2 * stride, e.keyBits, e.w⟩
        if ko = kn then do
          let j ← readBitsAtGenProg
            ⟨e.streamBase, e.oldSortBitOff + st.1 * stride + e.keyBits, e.idxBits, e.w⟩
          let i ← readBitsAtGenProg
            ⟨e.streamBase, e.newSortBitOff + st.2 * stride + e.keyBits, e.idxBits, e.w⟩
          writeBitsAtGenProg
            (⟨e.streamBase, e.nextBitOff + i * e.ptrBits, e.ptrBits, e.w⟩, j + 1)
          writeBitsAtGenProg
            (⟨e.streamBase, e.prevBitOff + j * e.ptrBits, e.ptrBits, e.w⟩, i + 1)
          pure (st.1 + 1, st.2 + 1)
        else if ko < kn then pure (st.1 + 1, st.2) else pure (st.1, st.2 + 1)
      else do
        let _ ← readBitsAtGenProg ⟨e.streamBase, 0, 1, e.w⟩
        pure st
    else do
      let _ ← readBitsAtGenProg ⟨e.streamBase, 0, 1, e.w⟩
      pure st

private def MergeNextPrevStepPre (w : ℕ) : NextPrevMergeEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, st), s =>
    ∃ totalBits,
      NextPrevMergeLayout w totalBits e s ∧ 0 < e.len ∧ st.1 ≤ e.len ∧ st.2 ≤ e.len ∧
      (∀ a : Fin e.len, readMergeIdx e e.oldSortBitOff a.val s.mem < e.len) ∧
      (∀ b : Fin e.len, readMergeIdx e e.newSortBitOff b.val s.mem < e.len)

private theorem elem_slice_bounds {base i len width : ℕ} (hi : i < len) :
    base ≤ base + i * width ∧ base + i * width + width ≤ base + len * width := by
  have hm : (i + 1) * width ≤ len * width := Nat.mul_le_mul_right width hi
  rw [Nat.add_mul, Nat.one_mul] at hm
  exact ⟨Nat.le_add_right _ _, by omega⟩

private theorem elem_slice_disj {base i j width : ℕ} (hne : i ≠ j) :
    base + i * width + width ≤ base + j * width ∨
    base + j * width + width ≤ base + i * width := by
  by_cases hlt : i < j
  · have hm := Nat.mul_le_mul_right width (show i + 1 ≤ j by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    exact Or.inl (by omega)
  · have hm := Nat.mul_le_mul_right width (show j + 1 ≤ i by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    exact Or.inr (by omega)

private theorem realizes_mergeNextPrevStep :
    Realizes .exact mergeNextPrevStepProg WordEncoding.encode WordEncoding.encode
      MergeNextPrevStepPre (fun _ _ => 0) := by
  unfold mergeNextPrevStepProg
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨e, st⟩
    dsimp only at *
    obtain ⟨totalBits, hl, hlen_pos, hpo_le, hpn_le, ho_idx, hn_idx⟩ := h
    have hw := pos_of_packedWords_le hmem hl.streamEnd_le_frontier
    have hw2 := hl.two_le_w hmem
    have h4 : 4 ≤ 2 ^ w := (by decide : 4 = 2 ^ 2).symm ▸ Nat.pow_le_pow_right Nat.two_pos hw2
    have htb_pos : 0 < totalBits := by
      have := hl.ptrBits_pos
      have := hl.next_le
      have : 1 ≤ e.len * e.ptrBits := Nat.mul_pos hlen_pos hl.ptrBits_pos
      omega
    have hfit_tb := hl.fit_totalBits
    have hfit_two := hl.fit_two_len
    have hew := hl.w_eq
    have hfit_stride : Fits w (e.keyBits + e.idxBits) := hfit_tb.of_le
      (le_trans (Nat.le_mul_of_pos_left _ hlen_pos) (le_trans (Nat.le_add_left _ _) hl.oldSort_le))
    have hfit0 : Fits w 0 := Nat.two_pow_pos w
    have hfit1 : Fits w 1 := Nat.one_lt_two_pow hw.ne'
    have hfit_po : Fits w st.1 := hfit_two.of_le (by omega)
    have hfit_pn : Fits w st.2 := hfit_two.of_le (by omega)
    have hfit_sb : Fits w e.streamBase :=
      hmem.frontier_fits.of_le (le_trans (Nat.le_add_right _ _) hl.streamEnd_le_frontier)
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    repeat rw [clientState_writeBitsAtGenProg] at *
    simp only [hew] at *
    have hew' : e.w = w := hl.w_eq
    first
      | fits
      | exact ⟨totalBits, rfl, hw, Nat.succ_le_of_lt hw, htb_pos, hl.streamEnd_le_frontier⟩
      | (have hpo : st.1 < e.len := by assumption
         have hpn : st.2 < e.len := by assumption
         have hj_lt := ho_idx ⟨st.1, hpo⟩
         have hi_lt := hn_idx ⟨st.2, hpn⟩
         dsimp only [readMergeIdx] at hj_lt hi_lt
         rw [hew'] at hj_lt hi_lt
         obtain ⟨hko, hkn, hj, hi, hnx, hpr, -, -, -, hf1, hf2, hf3, hf4, hf5, hf6,
           hf7, hf8, -, -⟩ := hl.step_bounds hmem hpo hpn hj_lt hi_lt
         first
           | exact hf1 | exact hf2 | exact hf3 | exact hf4 | exact hf5 | exact hf6
           | exact hf7 | exact hf8
           | exact ⟨totalBits, rfl, hw, hl.keyBits_le, hko, hl.streamEnd_le_frontier⟩
           | exact ⟨totalBits, rfl, hw, hl.keyBits_le, hkn, hl.streamEnd_le_frontier⟩
           | exact ⟨totalBits, rfl, hw, hl.idxBits_le, hj, hl.streamEnd_le_frontier⟩
           | exact ⟨totalBits, rfl, hw, hl.idxBits_le, hi, hl.streamEnd_le_frontier⟩
           | exact ⟨totalBits, rfl, hw, hl.ptrBits_le, hnx, hl.streamEnd_le_frontier⟩
           | exact ⟨totalBits, rfl, hw, hl.ptrBits_le, hpr, hl.streamEnd_le_frontier⟩)

private def mergeNextPrevLoopProg : (NextPrevMergeEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((e, st), fuel) => iterate mergeNextPrevStepProg e fuel st

private theorem realizes_mergeNextPrevLoop :
    Realizes .exact mergeNextPrevLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, st), fuel) s =>
        iterationSafe mergeNextPrevStepProg MergeNextPrevStepPre w e fuel st s)
      (fun _ _ => 0) := by
  unfold mergeNextPrevLoopProg
  exact Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_mergeNextPrevStep
    fun ⟨e, st⟩ s => by
      dsimp only [mergeNextPrevStepProg]
      split_ifs <;> prog_cost [memoryCost_readBitsAtGenProg]

/-- Safety domain for `buildNextPrevMergeProg`; callers discharge it via
`buildNextPrevMerge_spec`. -/
def NextPrevMergePre (w : ℕ) (e : NextPrevMergeEnv) (s : Memory.State) : Prop :=
  ∃ totalBits,
    NextPrevMergeLayout w totalBits e s ∧
    (∀ a : Fin e.len, readMergeIdx e e.oldSortBitOff a.val s.mem < e.len) ∧
    (∀ b : Fin e.len, readMergeIdx e e.newSortBitOff b.val s.mem < e.len)

/-- Linear-time `O(len)` builder populating `next[0 .. len - 1]` and `prev[0 .. len - 1]` from two
already-sorted `(key, idx)` arrays (`oldSorted`, `newSorted`) via two `zeroBucketLoopProg` passes
(`len` steps each) and a flat `2 * len`-step merge scan. -/
@[irreducible] def buildNextPrevMergeProg (e : NextPrevMergeEnv) : Memory.Prog Unit := do
  let _ ← zeroBucketLoopProg ((e.cNext, 0), e.len)
  let _ ← zeroBucketLoopProg ((e.cPrev, 0), e.len)
  let _ ← mergeNextPrevLoopProg ((e, (0, 0)), 2 * e.len)
  pure ()

/-! ## Section 2: Merge Invariant, Step Specification, and Loop Verification -/

private def MergePairsLoaded (e : NextPrevMergeEnv) (oldKey newKey : Fin e.len → ℕ)
    (oldIdx newIdx : Fin e.len → Fin e.len) (mem : ℕ → ℕ) : Prop :=
  (∀ a : Fin e.len, readMergeKey e e.oldSortBitOff a.val mem = oldKey a ∧
    readMergeIdx e e.oldSortBitOff a.val mem = (oldIdx a).val) ∧
  (∀ b : Fin e.len, readMergeKey e e.newSortBitOff b.val mem = newKey b ∧
    readMergeIdx e e.newSortBitOff b.val mem = (newIdx b).val)

private theorem readMergePair_eq_of_frame {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {s : Memory.State} (hl : NextPrevMergeLayout w totalBits e s) {mem mem' : ℕ → ℕ}
    (hfm : ∀ off width, mergeFramePred e off width →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w mem)
    {arrOff : ℕ}
    (hdn : e.nextBitOff + e.len * e.ptrBits ≤ arrOff ∨
      arrOff + e.len * (e.keyBits + e.idxBits) ≤ e.nextBitOff)
    (hdp : e.prevBitOff + e.len * e.ptrBits ≤ arrOff ∨
      arrOff + e.len * (e.keyBits + e.idxBits) ≤ e.prevBitOff) (c : Fin e.len) :
    readMergeKey e arrOff c.val mem' = readMergeKey e arrOff c.val mem ∧
    readMergeIdx e arrOff c.val mem' = readMergeIdx e arrOff c.val mem := by
  have hc : c.val + 1 ≤ e.len := c.isLt
  have hdisj : ∀ off width, arrOff ≤ off → off + width ≤ arrOff + e.len * (e.keyBits + e.idxBits) →
      mergeFramePred e off width := fun off width ho1 ho2 =>
    ⟨by rcases hdn with h | h <;> [right; left] <;> omega,
     by rcases hdp with h | h <;> [right; left] <;> omega⟩
  refine ⟨?_, ?_⟩
  · dsimp only [readMergeKey]
    rw [hl.w_eq, hfm _ _ (hdisj _ _ (by stride_omega) (by stride_omega))]
  · dsimp only [readMergeIdx]
    rw [hl.w_eq, hfm _ _ (hdisj _ _ (by stride_omega) (by stride_omega))]

private theorem mergeIdx_lt_of_frame {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {s : Memory.State} (hl : NextPrevMergeLayout w totalBits e s) {mem mem' : ℕ → ℕ}
    (hfm : ∀ off width, mergeFramePred e off width →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w mem)
    (ho : ∀ a : Fin e.len, readMergeIdx e e.oldSortBitOff a.val mem < e.len)
    (hn : ∀ b : Fin e.len, readMergeIdx e e.newSortBitOff b.val mem < e.len) :
    (∀ a : Fin e.len, readMergeIdx e e.oldSortBitOff a.val mem' < e.len) ∧
    (∀ b : Fin e.len, readMergeIdx e e.newSortBitOff b.val mem' < e.len) :=
  ⟨fun a => (readMergePair_eq_of_frame hl hfm hl.next_disj_old hl.prev_disj_old a).2.symm ▸
      ho a,
   fun b => (readMergePair_eq_of_frame hl hfm hl.next_disj_new hl.prev_disj_new b).2.symm ▸
      hn b⟩

private theorem mergePairs_congr {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {oldKey newKey : Fin e.len → ℕ} {oldIdx newIdx : Fin e.len → Fin e.len}
    {mem mem' : ℕ → ℕ} {s : Memory.State} (hl : NextPrevMergeLayout w totalBits e s)
    (heq : ∀ off width, mergeFramePred e off width →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w mem)
    (hld : MergePairsLoaded e oldKey newKey oldIdx newIdx mem) :
    MergePairsLoaded e oldKey newKey oldIdx newIdx mem' :=
  ⟨fun a => ⟨(readMergePair_eq_of_frame hl heq hl.next_disj_old hl.prev_disj_old a).1.trans
      (hld.1 a).1,
    (readMergePair_eq_of_frame hl heq hl.next_disj_old hl.prev_disj_old a).2.trans
      (hld.1 a).2⟩,
   fun b => ⟨(readMergePair_eq_of_frame hl heq hl.next_disj_new hl.prev_disj_new b).1.trans
      (hld.2 b).1,
    (readMergePair_eq_of_frame hl heq hl.next_disj_new hl.prev_disj_new b).2.trans
      (hld.2 b).2⟩⟩

private structure MergeInv (e : NextPrevMergeEnv) (oldKey newKey : Fin e.len → ℕ)
    (oldIdx newIdx : Fin e.len → Fin e.len) (st : ℕ × ℕ) (mem : ℕ → ℕ) : Prop where
  po_le : st.1 ≤ e.len
  pn_le : st.2 ≤ e.len
  old_sorted_lt : ∀ a : Fin e.len, a.val < st.1 → ∀ b : Fin e.len, st.2 ≤ b.val →
    oldKey a < newKey b
  new_sorted_lt : ∀ b : Fin e.len, b.val < st.2 → ∀ a : Fin e.len, st.1 ≤ a.val →
    newKey b < oldKey a
  next_ok : ∀ i : Fin e.len,
    (∀ a b : Fin e.len, a.val < st.1 → b.val < st.2 → newIdx b = i →
      oldKey a = newKey b → readMergeNext e mem i.val = (oldIdx a).val + 1) ∧
    ((∀ a b : Fin e.len, a.val < st.1 → b.val < st.2 → newIdx b = i →
      oldKey a ≠ newKey b) → readMergeNext e mem i.val = 0)
  prev_ok : ∀ j : Fin e.len,
    (∀ a b : Fin e.len, a.val < st.1 → b.val < st.2 → oldIdx a = j →
      oldKey a = newKey b → readMergePrev e mem j.val = (newIdx b).val + 1) ∧
    ((∀ a b : Fin e.len, a.val < st.1 → b.val < st.2 → oldIdx a = j →
      oldKey a ≠ newKey b) → readMergePrev e mem j.val = 0)

private theorem mergeInv_of_no_new_match {e : NextPrevMergeEnv}
    {oldKey newKey : Fin e.len → ℕ} {oldIdx newIdx : Fin e.len → Fin e.len}
    {st st' : ℕ × ℕ} {mem : ℕ → ℕ} (hinv : MergeInv e oldKey newKey oldIdx newIdx st mem)
    (hpo_le : st'.1 ≤ e.len) (hpn_le : st'.2 ≤ e.len)
    (hpo_ge : st.1 ≤ st'.1) (hpn_ge : st.2 ≤ st'.2)
    (hos : ∀ a : Fin e.len, a.val < st'.1 → ∀ b : Fin e.len, st'.2 ≤ b.val → oldKey a < newKey b)
    (hns : ∀ b : Fin e.len, b.val < st'.2 → ∀ a : Fin e.len, st'.1 ≤ a.val → newKey b < oldKey a)
    (hmatch : ∀ a b : Fin e.len, a.val < st'.1 → b.val < st'.2 → oldKey a = newKey b →
      a.val < st.1 ∧ b.val < st.2) :
    MergeInv e oldKey newKey oldIdx newIdx st' mem :=
  ⟨hpo_le, hpn_le, hos, hns,
    fun i => ⟨fun a b ha hb hi hke =>
        let ⟨ha0, hb0⟩ := hmatch a b ha hb hke
        (hinv.next_ok i).1 a b ha0 hb0 hi hke,
      fun hno => (hinv.next_ok i).2 fun a b ha hb hi => hno a b (by omega) (by omega) hi⟩,
    fun j => ⟨fun a b ha hb hj hke =>
        let ⟨ha0, hb0⟩ := hmatch a b ha hb hke
        (hinv.prev_ok j).1 a b ha0 hb0 hj hke,
      fun hno => (hinv.prev_ok j).2 fun a b ha hb hj => hno a b (by omega) (by omega) hj⟩⟩

private theorem mergeOrder_advance {len kA kB : ℕ} {keyA keyB : Fin len → ℕ}
    (hsnB : StrictMono keyB) (hkA : kA < len) (hkB : kB < len)
    (hlt : keyA ⟨kA, hkA⟩ < keyB ⟨kB, hkB⟩)
    (hos : ∀ a : Fin len, a.val < kA → ∀ b : Fin len, kB ≤ b.val → keyA a < keyB b)
    (hns : ∀ b : Fin len, b.val < kB → ∀ a : Fin len, kA ≤ a.val → keyB b < keyA a) :
    (∀ a : Fin len, a.val < kA + 1 → ∀ b : Fin len, kB ≤ b.val → keyA a < keyB b) ∧
    (∀ a b : Fin len, a.val < kA + 1 → b.val < kB → keyA a = keyB b →
      a.val < kA ∧ b.val < kB) := by
  refine ⟨fun a ha b hb => ?_, fun a b ha hb hke => ⟨?_, hb⟩⟩
  · by_cases hae : a.val = kA
    · have ha0 : a = ⟨kA, hkA⟩ := Fin.ext hae
      rw [ha0]
      exact hlt.trans_le (hsnB.monotone (Fin.le_def.mpr hb))
    · exact hos a (by omega) b hb
  · by_contra hge
    have := hns b hb ⟨kA, hkA⟩ le_rfl
    have ha0 : a = ⟨kA, hkA⟩ := Fin.ext (show a.val = kA by omega)
    rw [ha0] at hke
    omega

private theorem mergeInv_advance_po {e : NextPrevMergeEnv}
    {oldKey newKey : Fin e.len → ℕ} {oldIdx newIdx : Fin e.len → Fin e.len}
    (hsn : StrictMono newKey) {st : ℕ × ℕ} {mem : ℕ → ℕ}
    (hpo : st.1 < e.len) (hpn : st.2 < e.len)
    (hlt : oldKey ⟨st.1, hpo⟩ < newKey ⟨st.2, hpn⟩)
    (hinv : MergeInv e oldKey newKey oldIdx newIdx st mem) :
    MergeInv e oldKey newKey oldIdx newIdx (st.1 + 1, st.2) mem :=
  have ⟨hos, hm⟩ := mergeOrder_advance hsn hpo hpn hlt hinv.old_sorted_lt hinv.new_sorted_lt
  mergeInv_of_no_new_match hinv hpo hinv.pn_le (Nat.le_succ _) le_rfl
    hos (fun b hb a ha => hinv.new_sorted_lt b hb a (by omega)) hm

private theorem mergeInv_advance_pn {e : NextPrevMergeEnv}
    {oldKey newKey : Fin e.len → ℕ} {oldIdx newIdx : Fin e.len → Fin e.len}
    (hso : StrictMono oldKey) {st : ℕ × ℕ} {mem : ℕ → ℕ}
    (hpo : st.1 < e.len) (hpn : st.2 < e.len)
    (hgt : newKey ⟨st.2, hpn⟩ < oldKey ⟨st.1, hpo⟩)
    (hinv : MergeInv e oldKey newKey oldIdx newIdx st mem) :
    MergeInv e oldKey newKey oldIdx newIdx (st.1, st.2 + 1) mem :=
  have ⟨hns, hm⟩ := mergeOrder_advance hso hpn hpo hgt hinv.new_sorted_lt hinv.old_sorted_lt
  mergeInv_of_no_new_match hinv hinv.po_le hpn le_rfl (Nat.le_succ _)
    (fun a ha b hb => hinv.old_sorted_lt a ha b (by omega)) hns
    fun a b ha hb hke => (hm b a hb ha hke.symm).symm

private theorem mergeSide_ok_step {len kA kB : ℕ}
    {keyA keyB : Fin len → ℕ} {idxA idxB : Fin len → Fin len} {readOld readNew : Fin len → ℕ}
    (hsoA : StrictMono keyA) (hinB : Function.Injective idxB)
    (hkA : kA < len) (hkB : kB < len)
    (heq : keyA ⟨kA, hkA⟩ = keyB ⟨kB, hkB⟩)
    (hnot_lt : ∀ b : Fin len, b.val < kB → ∀ a : Fin len, kA ≤ a.val → keyB b < keyA a)
    (hold : ∀ x : Fin len,
      (∀ a b : Fin len, a.val < kA → b.val < kB → idxB b = x →
        keyA a = keyB b → readOld x = (idxA a).val + 1) ∧
      ((∀ a b : Fin len, a.val < kA → b.val < kB → idxB b = x →
        keyA a ≠ keyB b) → readOld x = 0))
    (hout : ∀ x : Fin len, readNew x =
      if x = idxB ⟨kB, hkB⟩ then (idxA ⟨kA, hkA⟩).val + 1 else readOld x) :
    ∀ x : Fin len,
      (∀ a b : Fin len, a.val < kA + 1 → b.val < kB + 1 → idxB b = x →
        keyA a = keyB b → readNew x = (idxA a).val + 1) ∧
      ((∀ a b : Fin len, a.val < kA + 1 → b.val < kB + 1 → idxB b = x →
        keyA a ≠ keyB b) → readNew x = 0) := by
  intro x
  refine ⟨fun a b ha hb hx hke => ?_, fun hno => ?_⟩
  · by_cases hxx : x = idxB ⟨kB, hkB⟩
    · rw [hout x, ite_eq_left hxx]
      have hbb : b = ⟨kB, hkB⟩ := hinB (hx.trans hxx)
      rw [hsoA.injective (hke.trans (by rw [hbb, heq]))]
    · rw [hout x, ite_eq_right hxx]
      have hblt : b.val < kB := by
        by_contra hge
        exact hxx (hx.symm.trans (congrArg idxB (Fin.ext (by omega : b.val = kB))))
      have halt : a.val < kA := by
        by_contra hge
        have := hnot_lt b hblt a (by omega)
        omega
      exact (hold x).1 a b halt hblt hx hke
  · have hno_x : x ≠ idxB ⟨kB, hkB⟩ := fun h =>
      hno ⟨kA, hkA⟩ ⟨kB, hkB⟩ (Nat.lt_succ_self _) (Nat.lt_succ_self _) h.symm heq
    rw [hout x, ite_eq_right hno_x]
    exact (hold x).2 fun a b ha hb hx => hno a b (by omega) (by omega) hx

private theorem readBitsAt_writeBitsAt_elem {base arrOff width w len val : ℕ}
    (hw : 0 < w) (hval : val < 2 ^ width) (mem : ℕ → ℕ) (i j : Fin len) :
    readBitsAt base (arrOff + i.val * width) width w
        (writeBitsAt base (arrOff + j.val * width) width w mem val) =
      if i = j then val else readBitsAt base (arrOff + i.val * width) width w mem := by
  by_cases hij : i = j
  · rw [ite_eq_left hij, hij]
    exact readBitsAt_writeBitsAt_self _ _ _ w _ hval
  · rw [ite_eq_right hij]
    exact readBitsAt_writeBitsAt_of_disjoint hw
      (elem_slice_disj fun h => hij (Fin.ext h)).symm _ _

private theorem readBitsAt_writePair_elem {base arrA arrB width w len valA valB : ℕ}
    (hw : 0 < w) (hdisj : arrA + len * width ≤ arrB ∨ arrB + len * width ≤ arrA)
    (hvalA : valA < 2 ^ width) (mem : ℕ → ℕ) (iA jA jB : Fin len) :
    readBitsAt base (arrA + iA.val * width) width w
        (writeBitsAt base (arrB + jB.val * width) width w
          (writeBitsAt base (arrA + jA.val * width) width w mem valA) valB) =
      if iA = jA then valA else readBitsAt base (arrA + iA.val * width) width w mem := by
  have hiA := elem_slice_bounds (base := arrA) (width := width) iA.isLt
  have hjB := elem_slice_bounds (base := arrB) (width := width) jB.isLt
  rw [readBitsAt_writeBitsAt_of_disjoint hw
    (by rcases hdisj with h | h <;> [right; left] <;> omega)]
  exact readBitsAt_writeBitsAt_elem hw hvalA mem iA jA

private theorem mergeInv_match_step {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {oldKey newKey : Fin e.len → ℕ} {oldIdx newIdx : Fin e.len → Fin e.len}
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    {s : Memory.State} {st : ℕ × ℕ} (hl : NextPrevMergeLayout w totalBits e s) (hw : 0 < w)
    (hpo : st.1 < e.len) (hpn : st.2 < e.len)
    (heq : oldKey ⟨st.1, hpo⟩ = newKey ⟨st.2, hpn⟩)
    (hinv : MergeInv e oldKey newKey oldIdx newIdx st s.mem) :
    let jf := oldIdx ⟨st.1, hpo⟩
    let i_f := newIdx ⟨st.2, hpn⟩
    let m1 := writeBitsAt e.streamBase (e.nextBitOff + i_f.val * e.ptrBits) e.ptrBits w
      s.mem (jf.val + 1)
    let m2 := writeBitsAt e.streamBase (e.prevBitOff + jf.val * e.ptrBits) e.ptrBits w
      m1 (i_f.val + 1)
    MergeInv e oldKey newKey oldIdx newIdx (st.1 + 1, st.2 + 1) m2 := by
  intro jf i_f m1 m2
  have hnx_m2 : ∀ i : Fin e.len, readMergeNext e m2 i.val =
      if i = i_f then jf.val + 1 else readMergeNext e s.mem i.val := fun i => by
    dsimp only [readMergeNext]
    rw [hl.w_eq]
    exact readBitsAt_writePair_elem hw hl.next_disj_prev
      (lt_of_lt_of_le (Nat.add_lt_add_right jf.isLt 1) hl.len_lt_pow) s.mem i i_f jf
  have hpr_m2 : ∀ j : Fin e.len, readMergePrev e m2 j.val =
      if j = jf then i_f.val + 1 else readMergePrev e s.mem j.val := fun j => by
    have hj := elem_slice_bounds (base := e.prevBitOff) (width := e.ptrBits) j.isLt
    have hif := elem_slice_bounds (base := e.nextBitOff) (width := e.ptrBits) i_f.isLt
    dsimp only [readMergePrev, m2, m1]
    rw [hl.w_eq, readBitsAt_writeBitsAt_elem hw
        (lt_of_lt_of_le (Nat.add_lt_add_right i_f.isLt 1) hl.len_lt_pow) m1 j jf,
      readBitsAt_writeBitsAt_of_disjoint hw
        (by rcases hl.next_disj_prev with h | h <;> [left; right] <;> omega)]
  have hnx_step := mergeSide_ok_step hso hin hpo hpn heq hinv.new_sorted_lt hinv.next_ok hnx_m2
  have hpr_ok : ∀ x : Fin e.len,
      (∀ b a : Fin e.len, b.val < st.2 → a.val < st.1 → oldIdx a = x →
        newKey b = oldKey a → readMergePrev e s.mem x.val = (newIdx b).val + 1) ∧
      ((∀ b a : Fin e.len, b.val < st.2 → a.val < st.1 → oldIdx a = x →
        newKey b ≠ oldKey a) → readMergePrev e s.mem x.val = 0) := fun x =>
    ⟨fun b a hb ha hx hke => (hinv.prev_ok x).1 a b ha hb hx hke.symm,
     fun hno => (hinv.prev_ok x).2 fun a b ha hb hx hke => hno b a hb ha hx hke.symm⟩
  have hpr_step' := mergeSide_ok_step hsn hio hpn hpo heq.symm hinv.old_sorted_lt hpr_ok hpr_m2
  have hpr_step : ∀ j : Fin e.len,
      (∀ a b : Fin e.len, a.val < st.1 + 1 → b.val < st.2 + 1 → oldIdx a = j →
        oldKey a = newKey b → readMergePrev e m2 j.val = (newIdx b).val + 1) ∧
      ((∀ a b : Fin e.len, a.val < st.1 + 1 → b.val < st.2 + 1 → oldIdx a = j →
        oldKey a ≠ newKey b) → readMergePrev e m2 j.val = 0) := fun j =>
    ⟨fun a b ha hb hj hke => (hpr_step' j).1 b a hb ha hj hke.symm,
     fun hno => (hpr_step' j).2 fun b a hb ha hj hke => hno a b ha hb hj hke.symm⟩
  refine ⟨hpo, hpn, fun a ha b hb => ?_, fun b hb a ha => ?_, hnx_step, hpr_step⟩
  · have halt : a.val ≤ st.1 := Nat.lt_succ_iff.mp ha
    exact (hso.monotone (Fin.le_def.mpr halt)).trans_lt
      (lt_of_eq_of_lt heq (hsn (Fin.lt_def.mpr (by omega : st.2 < b.val))))
  · have hblt : b.val ≤ st.2 := Nat.lt_succ_iff.mp hb
    exact (hsn.monotone (Fin.le_def.mpr hblt)).trans_lt
      (lt_of_eq_of_lt heq.symm (hso (Fin.lt_def.mpr (by omega : st.1 < a.val))))

private theorem writeMatchPair_ft {w totalBits iVal jVal : ℕ} {e : NextPrevMergeEnv}
    {s : Memory.State} (hl : NextPrevMergeLayout w totalBits e s)
    (hw : 0 < w) (hwf : Memory.WellFormed w s) (hi_lt : iVal < e.len) (hj_lt : jVal < e.len)
    (ret : ℕ × ℕ) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    let m1 := writeBitsAt e.streamBase (e.nextBitOff + iVal * e.ptrBits) e.ptrBits w s.mem
      (jVal + 1)
    let m2 := writeBitsAt e.streamBase (e.prevBitOff + jVal * e.ptrBits) e.ptrBits w m1
      (iVal + 1)
    Memory.FramedTriple w s
      (do
        writeBitsAtGenProg
          (⟨e.streamBase, e.nextBitOff + iVal * e.ptrBits, e.ptrBits, w⟩, jVal + 1)
        writeBitsAtGenProg
          (⟨e.streamBase, e.prevBitOff + jVal * e.ptrBits, e.ptrBits, w⟩, iVal + 1)
        pure ret)
      8 S fun st' s' =>
      st' = ret ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧ s'.mem = m2 ∧
      (∀ off width, mergeFramePred e off width →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have hi_bd := elem_slice_bounds (base := e.nextBitOff) (width := e.ptrBits) hi_lt
  have hj_bd := elem_slice_bounds (base := e.prevBitOff) (width := e.ptrBits) hj_lt
  have := hl.ptrBits_pos
  have hnx_lt : e.nextBitOff + iVal * e.ptrBits < totalBits :=
    lt_of_lt_of_le (by omega) hl.next_le
  have hpr_lt : e.prevBitOff + jVal * e.ptrBits < totalBits :=
    lt_of_lt_of_le (by omega) hl.prev_le
  have hw1 := writeBitsAtGenProg_framedTriple_unit (w := w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := e.nextBitOff + iVal * e.ptrBits)
    (width := e.ptrBits) (val := jVal + 1) hl.ptrBits_le hnx_lt hwf hl.streamEnd_le_frontier
  have hwf1 := hwf.writeBitsAt (base := e.streamBase)
    (bitPos := e.nextBitOff + iVal * e.ptrBits) hl.ptrBits_le (jVal + 1)
  have hw2 := writeBitsAtGenProg_framedTriple_unit (w := w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := e.prevBitOff + jVal * e.ptrBits)
    (width := e.ptrBits) (val := iVal + 1) hl.ptrBits_le hpr_lt hwf1 hl.streamEnd_le_frontier
  framed_triple
  refine ⟨rfl, rfl, hwf1.writeBitsAt (base := e.streamBase)
      (bitPos := e.prevBitOff + jVal * e.ptrBits) hl.ptrBits_le (iVal + 1), rfl,
    fun off width ⟨hnx, hpr⟩ => ?_⟩
  rw [readBitsAt_writeBitsAt_of_disjoint hw
      (by rcases hpr with h | h <;> [right; left] <;> omega),
    readBitsAt_writeBitsAt_of_disjoint hw
      (by rcases hnx with h | h <;> [right; left] <;> omega)]

private theorem mergeNextPrevStep_done_ft {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {s : Memory.State} {st : ℕ × ℕ} (hl : NextPrevMergeLayout w totalBits e s)
    (hw : 0 < w) (hlen_pos : 0 < e.len) (hact : ¬(st.1 < e.len ∧ st.2 < e.len)) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    Memory.FramedTriple w s (mergeNextPrevStepProg (e, st)) 16 S fun st' s' =>
      st' = st ∧ s' = s := by
  have htb_pos : 0 < totalBits := by
    have : 1 ≤ e.len * e.ptrBits := Nat.mul_pos hlen_pos hl.ptrBits_pos
    have := hl.next_le
    omega
  have hdum : mergeNextPrevStepProg (e, st) =
      (do
        let _ ← readBitsAtGenProg ⟨e.streamBase, 0, 1, w⟩
        pure st) := by
    unfold mergeNextPrevStepProg
    dsimp only
    by_cases hpo : st.1 < e.len
    · rw [ite_eq_left hpo, ite_eq_right fun hpn => hact ⟨hpo, hpn⟩, hl.w_eq]
    · rw [ite_eq_right hpo, hl.w_eq]
  rw [hdum]
  exact (readBitsAtGenProg_framedTriple_bind (c₂ := 14) hw e.streamBase 0 1 htb_pos
    hl.streamEnd_le_frontier
    ((Memory.FramedTriple.pure (Q := fun st' s' => st' = st ∧ s' = s) ⟨rfl, rfl⟩).mono
      (Nat.zero_le 14) fun _ _ h => h)).mono (by omega) fun _ _ h => h

private abbrev mergeStepPost (w : ℕ) (e : NextPrevMergeEnv) (s : Memory.State)
    (st st' : ℕ × ℕ) (s' : Memory.State) : Prop :=
  s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
  st'.1 ≤ e.len ∧ st'.2 ≤ e.len ∧
  (∀ off width, mergeFramePred e off width →
    readBitsAt e.streamBase off width w s'.mem = readBitsAt e.streamBase off width w s.mem) ∧
  (¬(st.1 < e.len ∧ st.2 < e.len) → st' = st ∧ s' = s) ∧
  (∀ (_ : st.1 < e.len) (_ : st.2 < e.len),
    let ko := readMergeKey e e.oldSortBitOff st.1 s.mem
    let kn := readMergeKey e e.newSortBitOff st.2 s.mem
    let jVal := readMergeIdx e e.oldSortBitOff st.1 s.mem
    let iVal := readMergeIdx e e.newSortBitOff st.2 s.mem
    if ko = kn then
      st' = (st.1 + 1, st.2 + 1) ∧
      s'.mem = writeBitsAt e.streamBase (e.prevBitOff + jVal * e.ptrBits) e.ptrBits w
        (writeBitsAt e.streamBase (e.nextBitOff + iVal * e.ptrBits) e.ptrBits w s.mem
          (jVal + 1)) (iVal + 1)
    else if ko < kn then st' = (st.1 + 1, st.2) ∧ s'.mem = s.mem
    else st' = (st.1, st.2 + 1) ∧ s'.mem = s.mem)

private theorem mergeNextPrevStep_raw_ft {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {s : Memory.State} {st : ℕ × ℕ} (hwf : Memory.WellFormed w s)
    (hl : NextPrevMergeLayout w totalBits e s) (hlen_pos : 0 < e.len)
    (hpo_le : st.1 ≤ e.len) (hpn_le : st.2 ≤ e.len)
    (ho_idx : ∀ a : Fin e.len, readMergeIdx e e.oldSortBitOff a.val s.mem < e.len)
    (hn_idx : ∀ b : Fin e.len, readMergeIdx e e.newSortBitOff b.val s.mem < e.len) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    Memory.FramedTriple w s (mergeNextPrevStepProg (e, st)) 16 S (mergeStepPost w e s st) := by
  let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
  have hw := pos_of_packedWords_le hwf hl.streamEnd_le_frontier
  by_cases hact : st.1 < e.len ∧ st.2 < e.len
  · obtain ⟨hpo, hpn⟩ := hact
    have hj_lt := ho_idx ⟨st.1, hpo⟩
    have hi_lt := hn_idx ⟨st.2, hpn⟩
    dsimp only [readMergeIdx] at hj_lt hi_lt
    rw [hl.w_eq] at hj_lt hi_lt
    obtain ⟨hko_lt, hkn_lt, hj_pos, hi_pos, -, -, -, -, -, _⟩ :=
      hl.step_bounds hwf hpo hpn hj_lt hi_lt
    unfold mergeNextPrevStepProg
    dsimp only
    rw [ite_eq_left hpo, ite_eq_left hpn, hl.w_eq]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 14) hw _ _ _ hko_lt
      hl.streamEnd_le_frontier ?_
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 12) hw _ _ _ hkn_lt
      hl.streamEnd_le_frontier ?_
    set ko := readBitsAt e.streamBase (e.oldSortBitOff + st.1 * (e.keyBits + e.idxBits))
      e.keyBits w s.mem
    set kn := readBitsAt e.streamBase (e.newSortBitOff + st.2 * (e.keyBits + e.idxBits))
      e.keyBits w s.mem
    have hko_w : readMergeKey e e.oldSortBitOff st.1 s.mem = ko := by
      dsimp only [readMergeKey]
      rw [hl.w_eq]
    have hkn_w : readMergeKey e e.newSortBitOff st.2 s.mem = kn := by
      dsimp only [readMergeKey]
      rw [hl.w_eq]
    by_cases heq : ko = kn
    · rw [ite_eq_left heq]
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 10) hw _ _ _ hj_pos
        hl.streamEnd_le_frontier ?_
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 8) hw _ _ _ hi_pos
        hl.streamEnd_le_frontier ?_
      refine (writeMatchPair_ft hl hw hwf hi_lt hj_lt (st.1 + 1, st.2 + 1)).mono le_rfl
        fun st' s' ⟨hst', hfr', hwf', hm2, hfm'⟩ =>
        ⟨hfr', hwf', hst' ▸ hpo, hst' ▸ hpn, hfm', fun h => absurd ⟨hpo, hpn⟩ h, fun _ _ => by
          dsimp only [mergeStepPost]
          rw [hko_w, hkn_w, ite_eq_left heq]
          dsimp only [readMergeIdx]
          rw [hl.w_eq]
          exact ⟨hst', hm2⟩⟩
    · rw [ite_eq_right heq]
      have hpure : ∀ (ret : ℕ × ℕ) (h1 : ret.1 ≤ e.len) (h2 : ret.2 ≤ e.len)
          (hp : if ko < kn then ret = (st.1 + 1, st.2) ∧ s.mem = s.mem
            else ret = (st.1, st.2 + 1) ∧ s.mem = s.mem),
          Memory.FramedTriple w s (pure ret) 12 S (mergeStepPost w e s st) :=
        fun ret h1 h2 hp =>
          (Memory.FramedTriple.pure ⟨rfl, hwf, h1, h2, fun _ _ _ => rfl,
            fun h => absurd ⟨hpo, hpn⟩ h, fun _ _ => by
              dsimp only [mergeStepPost]
              rw [hko_w, hkn_w, ite_eq_right heq]
              exact hp⟩).mono (Nat.zero_le 12) fun _ _ h => h
      by_cases hlt : ko < kn
      · rw [ite_eq_left hlt]
        exact hpure (st.1 + 1, st.2) hpo hpn_le (ite_eq_left hlt ▸ ⟨rfl, rfl⟩)
      · rw [ite_eq_right hlt]
        exact hpure (st.1, st.2 + 1) hpo_le hpn (ite_eq_right hlt ▸ ⟨rfl, rfl⟩)
  · exact (mergeNextPrevStep_done_ft hl hw hlen_pos hact).mono le_rfl fun _ _ ⟨hst', hs'⟩ =>
      ⟨hs' ▸ rfl, hs' ▸ hwf, hst' ▸ hpo_le, hst' ▸ hpn_le, fun _ _ _ => hs' ▸ rfl,
        fun _ => ⟨hst', hs'⟩, fun hpo hpn => absurd ⟨hpo, hpn⟩ hact⟩

private theorem mergeNextPrevStep_ft {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {oldKey newKey : Fin e.len → ℕ} {oldIdx newIdx : Fin e.len → Fin e.len}
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    {s : Memory.State} {st : ℕ × ℕ}
    (hwf : Memory.WellFormed w s) (hl : NextPrevMergeLayout w totalBits e s)
    (hld : MergePairsLoaded e oldKey newKey oldIdx newIdx s.mem)
    (hinv : MergeInv e oldKey newKey oldIdx newIdx st s.mem) (hlen_pos : 0 < e.len) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    MergeNextPrevStepPre w (e, st) s ∧
    Memory.FramedTriple w s (mergeNextPrevStepProg (e, st)) 16 S fun st' s' =>
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      MergeInv e oldKey newKey oldIdx newIdx st' s'.mem ∧
      (¬(st.1 < e.len ∧ st.2 < e.len) → st' = st ∧ s' = s) ∧
      (st.1 < e.len ∧ st.2 < e.len → st.1 + st.2 + 1 ≤ st'.1 + st'.2) ∧
      (∀ off width, mergeFramePred e off width →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have hw := pos_of_packedWords_le hwf hl.streamEnd_le_frontier
  have ho_idx : ∀ a : Fin e.len, readMergeIdx e e.oldSortBitOff a.val s.mem < e.len :=
    fun a => (hld.1 a).2 ▸ (oldIdx a).isLt
  have hn_idx : ∀ b : Fin e.len, readMergeIdx e e.newSortBitOff b.val s.mem < e.len :=
    fun b => (hld.2 b).2 ▸ (newIdx b).isLt
  refine ⟨⟨totalBits, hl, hlen_pos, hinv.po_le, hinv.pn_le, ho_idx, hn_idx⟩, ?_⟩
  refine (mergeNextPrevStep_raw_ft hwf hl hlen_pos hinv.po_le hinv.pn_le ho_idx hn_idx).mono
    le_rfl fun st' s' ⟨hfr', hwf', _, _, hfm', hdone, hstep⟩ =>
    ⟨hfr', hwf', ?_, hdone, ?_, hfm'⟩
  · by_cases hact : st.1 < e.len ∧ st.2 < e.len
    · obtain ⟨hpo, hpn⟩ := hact
      have hs := hstep hpo hpn
      rw [(hld.1 ⟨st.1, hpo⟩).1, (hld.2 ⟨st.2, hpn⟩).1,
        (hld.1 ⟨st.1, hpo⟩).2, (hld.2 ⟨st.2, hpn⟩).2] at hs
      by_cases heq : oldKey ⟨st.1, hpo⟩ = newKey ⟨st.2, hpn⟩
      · rw [ite_eq_left heq] at hs
        exact hs.1 ▸ hs.2 ▸ mergeInv_match_step hso hsn hio hin hl hw hpo hpn heq hinv
      · rw [ite_eq_right heq] at hs
        by_cases hlt : oldKey ⟨st.1, hpo⟩ < newKey ⟨st.2, hpn⟩
        · rw [ite_eq_left hlt] at hs
          exact hs.1 ▸ hs.2 ▸ mergeInv_advance_po hsn hpo hpn hlt hinv
        · rw [ite_eq_right hlt] at hs
          exact hs.1 ▸ hs.2 ▸
            mergeInv_advance_pn hso hpo hpn (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm heq))
              hinv
    · exact (hdone hact).1 ▸ (hdone hact).2 ▸ hinv
  · intro ⟨hpo, hpn⟩
    have hs := hstep hpo hpn
    rw [(hld.1 ⟨st.1, hpo⟩).1, (hld.2 ⟨st.2, hpn⟩).1] at hs
    dsimp only at hs
    split_ifs at hs
    all_goals
      have hst' := hs.1
      rw [hst']
      dsimp only
      omega

private theorem mergeNextPrevStep_safe {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {s : Memory.State} {st : ℕ × ℕ} (hwf : Memory.WellFormed w s)
    (hl : NextPrevMergeLayout w totalBits e s) (hlen_pos : 0 < e.len)
    (hpo_le : st.1 ≤ e.len) (hpn_le : st.2 ≤ e.len)
    (ho_idx : ∀ a : Fin e.len, readMergeIdx e e.oldSortBitOff a.val s.mem < e.len)
    (hn_idx : ∀ b : Fin e.len, readMergeIdx e e.newSortBitOff b.val s.mem < e.len) :
    let s' := (Memory.spec 0).clientState s (mergeNextPrevStepProg (e, st))
    let st' := (Memory.spec 0).clientResult s (mergeNextPrevStepProg (e, st))
    Memory.WellFormed w s' ∧ NextPrevMergeLayout w totalBits e s' ∧
    st'.1 ≤ e.len ∧ st'.2 ≤ e.len ∧
    (∀ a : Fin e.len, readMergeIdx e e.oldSortBitOff a.val s'.mem < e.len) ∧
    (∀ b : Fin e.len, readMergeIdx e e.newSortBitOff b.val s'.mem < e.len) := by
  have hft := mergeNextPrevStep_raw_ft hwf hl hlen_pos hpo_le hpn_le ho_idx hn_idx
  obtain ⟨st', s', hst', hs', -, -, hfr', hwf', hpo', hpn', hfm', -, -⟩ := hft.exists_eq
  have ⟨ho', hn'⟩ := mergeIdx_lt_of_frame hl hfm' ho_idx hn_idx
  exact ⟨hs' ▸ hwf',
    { hl with streamEnd_le_frontier := (hs' ▸ hfr').symm ▸ hl.streamEnd_le_frontier },
    hst' ▸ hpo', hst' ▸ hpn', hs' ▸ ho', hs' ▸ hn'⟩

private theorem mergeNextPrevLoop_iterSafe {w totalBits : ℕ} {e : NextPrevMergeEnv} :
    ∀ fuel (st : ℕ × ℕ) (s : Memory.State),
      Memory.WellFormed w s → NextPrevMergeLayout w totalBits e s →
      0 < e.len → st.1 ≤ e.len → st.2 ≤ e.len →
      (∀ a : Fin e.len, readMergeIdx e e.oldSortBitOff a.val s.mem < e.len) →
      (∀ b : Fin e.len, readMergeIdx e e.newSortBitOff b.val s.mem < e.len) →
      iterationSafe mergeNextPrevStepProg MergeNextPrevStepPre w e fuel st s := by
  intro fuel
  induction fuel with
  | zero =>
    intros
    trivial
  | succ fuel ih =>
    intro st s hwf hl hlen_pos hpo_le hpn_le ho_idx hn_idx
    obtain ⟨hwf', hl', hpo', hpn', ho', hn'⟩ :=
      mergeNextPrevStep_safe hwf hl hlen_pos hpo_le hpn_le ho_idx hn_idx
    exact ⟨⟨totalBits, hl, hlen_pos, hpo_le, hpn_le, ho_idx, hn_idx⟩,
      ih _ _ hwf' hl' hlen_pos hpo' hpn' ho' hn'⟩

private theorem mergeNextPrevLoop_ft {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {oldKey newKey : Fin e.len → ℕ} {oldIdx newIdx : Fin e.len → Fin e.len}
    {s₀ s₁₂ : Memory.State} (hwf : Memory.WellFormed w s₁₂)
    (hl₀ : NextPrevMergeLayout w totalBits e s₀) (hfr : s₁₂.frontier = s₀.frontier)
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (hld : MergePairsLoaded e oldKey newKey oldIdx newIdx s₀.mem)
    (hinv₀ : MergeInv e oldKey newKey oldIdx newIdx (0, 0) s₁₂.mem)
    (hframe₀ : ∀ off width, mergeFramePred e off width →
      readBitsAt e.streamBase off width w s₁₂.mem = readBitsAt e.streamBase off width w s₀.mem) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    Memory.FramedTriple w s₁₂ (mergeNextPrevLoopProg ((e, (0, 0)), 2 * e.len)) (32 * e.len) S
      fun _ s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      MergeInv e oldKey newKey oldIdx newIdx (e.len, e.len) s'.mem ∧
      (∀ off width, mergeFramePred e off width →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  intro S
  by_cases hlen0 : e.len = 0
  · unfold mergeNextPrevLoopProg
    rw [hlen0, Nat.mul_zero]
    exact Memory.FramedTriple.pure
      ⟨hfr, hwf, { hinv₀ with po_le := hlen0 ▸ le_rfl, pn_le := hlen0 ▸ le_rfl }, hframe₀⟩
  · have hlen_pos : 0 < e.len := Nat.pos_of_ne_zero hlen0
    let inv (k : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop :=
      t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      MergeInv e oldKey newKey oldIdx newIdx st t.mem ∧
      (¬(st.1 < e.len ∧ st.2 < e.len) ∨ k ≤ st.1 + st.2) ∧
      (∀ off width, mergeFramePred e off width →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₀.mem)
    unfold mergeNextPrevLoopProg
    refine (Memory.FramedTriple.iterate inv
      ⟨hfr, hwf, hinv₀, Or.inr (Nat.zero_le _), hframe₀⟩
      (fun k _ st t ⟨ht_fr, htwf, ht_inv, ht_pot, ht_frame⟩ _ => by
        have hl_t : NextPrevMergeLayout w totalBits e t :=
          { hl₀ with streamEnd_le_frontier := ht_fr.symm ▸ hl₀.streamEnd_le_frontier }
        have hld_t := mergePairs_congr hl₀ ht_frame hld
        obtain ⟨hpre, hstep⟩ := mergeNextPrevStep_ft hso hsn hio hin htwf hl_t hld_t ht_inv hlen_pos
        refine ⟨hpre, hstep.mono le_rfl fun st' t' ⟨hfr', hwf', hinv', hstay', hinc', hfm'⟩ =>
          ⟨hfr'.trans ht_fr, hwf', hinv', ?_, fun off width hf =>
            (hfm' off width hf).trans (ht_frame off width hf)⟩⟩
        by_cases hact : st.1 < e.len ∧ st.2 < e.len
        · have hk : k ≤ st.1 + st.2 := ht_pot.resolve_left (not_not.mpr hact)
          exact Or.inr (le_trans (Nat.succ_le_succ hk) (hinc' hact))
        · exact Or.inl ((hstay' hact).1 ▸ hact))
      (fun st t ⟨hfr', hwf', hinv', hpot', hfm'⟩ _ => by
        have hdone : ¬(st.1 < e.len ∧ st.2 < e.len) :=
          hpot'.elim id fun hinc hact => by omega
        have hpo : st.1 = e.len ∨ st.2 = e.len := by
          have := hinv'.po_le
          have := hinv'.pn_le
          omega
        refine ⟨hfr', hwf', ?_, hfm'⟩
        refine mergeInv_of_no_new_match hinv' le_rfl le_rfl hinv'.po_le hinv'.pn_le
          (fun a ha b hb => absurd (b.isLt : b.val < e.len) (not_lt_of_ge hb))
          (fun b hb a ha => absurd (a.isLt : a.val < e.len) (not_lt_of_ge ha))
          fun a b ha hb hke => ?_
        rcases hpo with hst1 | hst2
        · refine ⟨lt_of_lt_of_eq a.isLt hst1.symm, ?_⟩
          by_contra hge
          have := hinv'.old_sorted_lt a (lt_of_lt_of_eq a.isLt hst1.symm) b (by omega)
          omega
        · refine ⟨?_, lt_of_lt_of_eq b.isLt hst2.symm⟩
          by_contra hge
          have := hinv'.new_sorted_lt b (lt_of_lt_of_eq b.isLt hst2.symm) a (by omega)
          omega)).2.mono (Nat.le_of_eq (by ring)) fun _ _ h => h

private theorem nextPrevMergePre_chain {w : ℕ} {e : NextPrevMergeEnv} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hpre : NextPrevMergePre w e s) :
    let s₁ := (Memory.spec 0).clientState s (zeroBucketLoopProg ((e.cNext, 0), e.len))
    let s₂ := (Memory.spec 0).clientState s₁ (zeroBucketLoopProg ((e.cPrev, 0), e.len))
    ZeroBucketLoopPre w ((e.cNext, 0), e.len) s ∧
    ZeroBucketLoopPre w ((e.cPrev, 0), e.len) s₁ ∧
    iterationSafe mergeNextPrevStepProg MergeNextPrevStepPre w e (2 * e.len) (0, 0) s₂ := by
  obtain ⟨totalBits, hl, ho_idx, hn_idx⟩ := hpre
  obtain ⟨hz1_pre, hz1_ft⟩ := zeroBucketLoop_spec hl.cNext_valid hwf
  obtain ⟨_, s₁, -, hs1, -, -, hfr1, hwf1, -, hframe1⟩ := hz1_ft.exists_eq
  have hl1 : NextPrevMergeLayout w totalBits e s₁ :=
    { hl with streamEnd_le_frontier := hfr1.symm ▸ hl.streamEnd_le_frontier }
  obtain ⟨hz2_pre, hz2_ft⟩ := zeroBucketLoop_spec hl1.cPrev_valid hwf1
  obtain ⟨_, s₂, -, hs2, -, -, hfr2, hwf2, -, hframe2⟩ := hz2_ft.exists_eq
  have hl2 : NextPrevMergeLayout w totalBits e s₂ :=
    { hl1 with streamEnd_le_frontier := hfr2.symm ▸ hl1.streamEnd_le_frontier }
  obtain ⟨ho2, hn2⟩ := mergeIdx_lt_of_frame hl
    (fun off width ⟨hnx, hpr⟩ => (hframe2 off width hpr).trans (hframe1 off width hnx))
    ho_idx hn_idx
  change (Memory.spec 0).clientState s (zeroBucketLoopProg ((e.cNext, 0), e.len)) = s₁ at hs1
  change (Memory.spec 0).clientState s₁ (zeroBucketLoopProg ((e.cPrev, 0), e.len)) = s₂ at hs2
  refine ⟨hz1_pre, by rwa [hs1], ?_⟩
  by_cases hlen0 : e.len = 0
  · rw [hlen0, Nat.mul_zero]
    trivial
  · rw [hs1, hs2]
    exact mergeNextPrevLoop_iterSafe (2 * e.len) (0, 0) s₂ hwf2 hl2
      (Nat.pos_of_ne_zero hlen0) (Nat.zero_le _) (Nat.zero_le _) ho2 hn2

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`buildNextPrevMergeProg`. -/
theorem realizes_buildNextPrevMerge :
    Realizes .exact buildNextPrevMergeProg WordEncoding.encode WordEncoding.encode
      NextPrevMergePre (fun _ _ => 0) := by
  unfold buildNextPrevMergeProg
  realize [realizes_zeroBucketLoop, realizes_mergeNextPrevLoop]
  all_goals
    obtain ⟨totalBits, hl, ho_idx, hn_idx⟩ := h
    obtain ⟨hz1, hz2, hm⟩ := nextPrevMergePre_chain hmem ⟨totalBits, hl, ho_idx, hn_idx⟩
    have hhw := pos_of_packedWords_le hmem hl.streamEnd_le_frontier
    have hw2 := hl.two_le_w hmem
    have hfit_tb := hl.fit_totalBits
    have hfit_two := hl.fit_two_len
    have h4 : 4 ≤ 2 ^ w := (by decide : 4 = 2 ^ 2).symm ▸ Nat.pow_le_pow_right Nat.two_pos hw2
    have hfr := hl.streamEnd_le_frontier
    have hew := hl.w_eq
    have := hl.ptrBits_pos
    have := hl.ptrBits_le
    have := hl.next_le
    have := hl.prev_le
    try dsimp only [NextPrevMergeEnv.cNext, NextPrevMergeEnv.cPrev]
    first | exact hz1 | exact hz2 | exact hm | fits

/-- Functional specification for `buildNextPrevMergeProg e`: given strictly increasing key arrays
`oldSorted` and `newSorted` representing `oldOff` and `newOff` via bijections
`oldIdx, newIdx : Fin len → Fin len`, sets `next[i] = j + 1` and `prev[j] = i + 1` iff
`newOff i = oldOff j` (and `0` otherwise), in `cost ≤ 40 * e.len` memory operations confined to
`[e.streamBase, e.streamBase + packedWords totalBits 1 w)` while preserving all disjoint
bitstream slices. -/
theorem buildNextPrevMerge_spec {w totalBits : ℕ} {e : NextPrevMergeEnv}
    {oldOff newOff : Fin e.len → ℕ} {oldKey newKey : Fin e.len → ℕ}
    {oldIdx newIdx : Fin e.len → Fin e.len} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hl : NextPrevMergeLayout w totalBits e s₀)
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Bijective oldIdx) (hin : Function.Bijective newIdx)
    (ho_key : ∀ a : Fin e.len, oldKey a = oldOff (oldIdx a))
    (hn_key : ∀ b : Fin e.len, newKey b = newOff (newIdx b))
    (hold_ld : ∀ a : Fin e.len, readMergeKey e e.oldSortBitOff a.val s₀.mem = oldKey a ∧
      readMergeIdx e e.oldSortBitOff a.val s₀.mem = (oldIdx a).val)
    (hnew_ld : ∀ b : Fin e.len, readMergeKey e e.newSortBitOff b.val s₀.mem = newKey b ∧
      readMergeIdx e e.newSortBitOff b.val s₀.mem = (newIdx b).val) :
    let prog := buildNextPrevMergeProg e
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    NextPrevMergePre w e s₀ ∧
    Memory.FramedTriple w s₀ prog (40 * e.len) S fun _ s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      (∀ i j : Fin e.len, newOff i = oldOff j →
        readMergeNext e s'.mem i.val = j.val + 1 ∧ readMergePrev e s'.mem j.val = i.val + 1) ∧
      (∀ i : Fin e.len, (∀ j : Fin e.len, newOff i ≠ oldOff j) →
        readMergeNext e s'.mem i.val = 0) ∧
      (∀ j : Fin e.len, (∀ i : Fin e.len, newOff i ≠ oldOff j) →
        readMergePrev e s'.mem j.val = 0) ∧
      (∀ off width,
        (off + width ≤ e.nextBitOff ∨ e.nextBitOff + e.len * e.ptrBits ≤ off) →
        (off + width ≤ e.prevBitOff ∨ e.prevBitOff + e.len * e.ptrBits ≤ off) →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  have hpre : NextPrevMergePre w e s₀ := ⟨totalBits, hl,
    fun a => (hold_ld a).2 ▸ (oldIdx a).isLt, fun b => (hnew_ld b).2 ▸ (newIdx b).isLt⟩
  obtain ⟨-, hz1_ft⟩ := zeroBucketLoop_spec hl.cNext_valid hwf₀
  obtain ⟨_, s₁, -, hs1, hz1_eq, -, hfr1, hwf1, hz1_z, hframe1⟩ := hz1_ft.exists_eq
  have hl1 : NextPrevMergeLayout w totalBits e s₁ :=
    { hl with streamEnd_le_frontier := hfr1.symm ▸ hl.streamEnd_le_frontier }
  obtain ⟨-, hz2_ft⟩ := zeroBucketLoop_spec hl1.cPrev_valid hwf1
  obtain ⟨_, s₁₂, -, hs12, hz2_eq, -, hfr2, hwf2, hz2_z, hframe2⟩ := hz2_ft.exists_eq
  have hinv₀ : MergeInv e oldKey newKey oldIdx newIdx (0, 0) s₁₂.mem :=
    ⟨Nat.zero_le _, Nat.zero_le _,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun i => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => by
        dsimp only [readMergeNext]
        dsimp only [NextPrevMergeEnv.cNext] at hz1_z
        dsimp only [NextPrevMergeEnv.cPrev] at hframe2
        rw [hl.w_eq, hframe2 _ _ (by rcases hl.next_disj_prev with h | h <;> [left; right] <;>
          stride_omega)]
        exact hz1_z i.val i.isLt⟩,
      fun j => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => by
        dsimp only [readMergePrev]
        dsimp only [NextPrevMergeEnv.cPrev] at hz2_z
        rw [hl.w_eq]
        exact hz2_z j.val j.isLt⟩⟩
  let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
  have hm_ft := mergeNextPrevLoop_ft hwf2 hl (hfr2.trans hfr1) hso hsn hio.1 hin.1
    ⟨hold_ld, hnew_ld⟩ hinv₀ fun off width ⟨hnx, hpr⟩ =>
    (hframe2 off width hpr).trans (hframe1 off width hnx)
  have hz1_eq' : Memory.FramedTriple w s₀ (zeroBucketLoopProg ((e.cNext, 0), e.len)) (4 * e.len) S
      fun r' t' => r' = _ ∧ t' = s₁ := hz1_eq
  have hz2_eq' : Memory.FramedTriple w s₁ (zeroBucketLoopProg ((e.cPrev, 0), e.len)) (4 * e.len) S
      fun r' t' => r' = _ ∧ t' = s₁₂ := hz2_eq
  refine ⟨hpre, ?_⟩
  unfold buildNextPrevMergeProg
  refine Memory.FramedTriple.mono
    (c := 4 * e.len + (4 * e.len + (32 * e.len + 0))) ?_ (by omega) fun _ _ h => h
  refine hz1_eq'.call_eq Set.Subset.rfl ?_
  refine hz2_eq'.call_eq Set.Subset.rfl ?_
  refine hm_ft.call Set.Subset.rfl fun _ s' ⟨hfr', hwf', hinv', hfm'⟩ _ => ?_
  refine Memory.FramedTriple.pure ⟨hfr', hwf', fun i j hij => ?_, fun i hno => ?_,
      fun j hno => ?_, fun off width hnx hpr => hfm' off width ⟨hnx, hpr⟩⟩
  · obtain ⟨a, ha⟩ := hio.2 j
    obtain ⟨b, hb⟩ := hin.2 i
    have hke : oldKey a = newKey b := by rw [ho_key a, hn_key b, ha, hb, hij]
    exact ⟨ha ▸ (hinv'.next_ok i).1 a b a.isLt b.isLt hb hke,
      hb ▸ (hinv'.prev_ok j).1 a b a.isLt b.isLt ha hke⟩
  · exact (hinv'.next_ok i).2 fun a b _ _ hb hke =>
      hno (oldIdx a) (by rw [← hb, ← hn_key b, ← hke, ho_key a])
  · exact (hinv'.prev_ok j).2 fun a b _ _ ha hke =>
      hno (newIdx b) (by rw [← ha, ← ho_key a, hke, hn_key b])

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witness -/

private example :
    let e : NextPrevMergeEnv := ⟨8, 0, 2, 2, 2, 2, 0, 8, 16, 20⟩
    let s₀ : Memory.State := ⟨fun a => if a = 0 then 53 else if a = 1 then 37
      else if a = 2 then 255 else if a = 3 then 11 else 0, 6⟩
    let s' := (Memory.spec 0).clientState s₀ (buildNextPrevMergeProg e)
    NextPrevMergeLayout 8 32 e s₀ ∧ NextPrevMergePre 8 e s₀ ∧
    readMergeNext e s'.mem 1 = 2 ∧ readMergeNext e s'.mem 0 = 0 ∧
    readMergePrev e s'.mem 1 = 2 ∧ readMergePrev e s'.mem 0 = 0 ∧
    readBitsAt 0 24 4 8 s'.mem = 11 := by
  intro e s₀ s'
  let oldOff : Fin 2 → ℕ := ![3, 1]
  let newOff : Fin 2 → ℕ := ![2, 1]
  let oldKey : Fin 2 → ℕ := ![1, 3]
  let newKey : Fin 2 → ℕ := ![1, 2]
  let oldIdx : Fin 2 → Fin 2 := ![1, 0]
  let newIdx : Fin 2 → Fin 2 := ![1, 0]
  have hwf₀ : Memory.WellFormed 8 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀]
    split_ifs <;> decide⟩
  have hl : NextPrevMergeLayout 8 32 e s₀ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, Or.inr (by decide), Or.inr (by decide), Or.inr (by decide),
      Or.inr (by decide), Or.inl (by decide), by decide, by decide⟩
  have hfin2 : ∀ {P : Fin 2 → Prop}, P 0 → P 1 → ∀ x, P x := fun h0 h1 x =>
    match x with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
  have hso : StrictMono oldKey :=
    hfin2 (hfin2 (fun h => absurd h (by decide)) (fun _ => by decide))
      (hfin2 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
  have hsn : StrictMono newKey :=
    hfin2 (hfin2 (fun h => absurd h (by decide)) (fun _ => by decide))
      (hfin2 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
  have hio : Function.Bijective oldIdx :=
    ⟨hfin2 (hfin2 (fun _ => rfl) (fun h => absurd h (by decide)))
        (hfin2 (fun h => absurd h (by decide)) (fun _ => rfl)),
      hfin2 ⟨1, rfl⟩ ⟨0, rfl⟩⟩
  have hin : Function.Bijective newIdx :=
    ⟨hfin2 (hfin2 (fun _ => rfl) (fun h => absurd h (by decide)))
        (hfin2 (fun h => absurd h (by decide)) (fun _ => rfl)),
      hfin2 ⟨1, rfl⟩ ⟨0, rfl⟩⟩
  have ho_key : ∀ a : Fin 2, oldKey a = oldOff (oldIdx a) := hfin2 rfl rfl
  have hn_key : ∀ b : Fin 2, newKey b = newOff (newIdx b) := hfin2 rfl rfl
  have hold_ld : ∀ a : Fin 2, readMergeKey e e.oldSortBitOff a.val s₀.mem = oldKey a ∧
      readMergeIdx e e.oldSortBitOff a.val s₀.mem = (oldIdx a).val :=
    hfin2 (by decide) (by decide)
  have hnew_ld : ∀ b : Fin 2, readMergeKey e e.newSortBitOff b.val s₀.mem = newKey b ∧
      readMergeIdx e e.newSortBitOff b.val s₀.mem = (newIdx b).val :=
    hfin2 (by decide) (by decide)
  obtain ⟨hpre, hft⟩ := buildNextPrevMerge_spec hwf₀ hl hso hsn hio hin ho_key hn_key hold_ld
    hnew_ld
  obtain ⟨_, s₁, -, hs₁, -, -, -, -, hm, hnn, hnp, hfm⟩ := hft.exists_eq
  have hm1 := hm 1 1 rfl
  have h0n := hnn 0 (hfin2 (by decide) (by decide))
  have h0p := hnp 0 (hfin2 (by decide) (by decide))
  have hfm0 := hfm 24 4 (Or.inr (by decide)) (Or.inr (by decide))
  have hs0_24 : readBitsAt 0 24 4 8 s₀.mem = 11 := by decide
  dsimp only [e, Fin.val_one, Fin.val_zero] at hm1 h0n h0p hfm0
  refine ⟨hl, hpre, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [s', hs₁] using hm1.1
  · simpa only [s', hs₁] using h0n
  · simpa only [s', hs₁] using hm1.2
  · simpa only [s', hs₁] using h0p
  · simpa only [s', hs₁, hs0_24] using hfm0

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

end
