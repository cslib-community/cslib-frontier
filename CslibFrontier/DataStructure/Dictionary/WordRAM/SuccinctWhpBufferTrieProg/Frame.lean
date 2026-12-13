/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Rt

/-!
# Opposite-Buffer and Static `BufEpFrame` Preservation Laws

Establishes `disjoint_hcm_items`, `BufRt.other_memRep` for disjoint in-place `BufRt` buffers,
and the static `BufEpFrame` preservation laws `BufEpFrame.mem_outside` and
`BufEpFrame.other_bufTrieMemRep`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.disjoint_hcm_items`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufRt.other_memRep`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufRt.memRep_empty`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufEpFrame.mem_outside`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufEpFrame.other_bufTrieMemRep`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp

/-- Disjointness of `(rt.hdrSet ∪ rt.childSet ∪ rt.metaSet)` from `rt.itemsSet`. -/
theorem disjoint_hcm_items {w : ℕ} {rt : BufRt} (hv : rt.Valid w) :
    Disjoint (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) rt.itemsSet := by
  rw [Set.disjoint_left]
  intro a ha1 ha2
  simp only [BufRt.hdrSet, BufRt.childSet, BufRt.metaSet, BufRt.itemsSet, BufRt.seg,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico] at ha1 ha2
  have := hv.hhdrNA
  have := hv.hhdrIA
  have := hv.hdisjCM
  have := hv.hdisjMI
  rcases ha1 with ((rfl | rfl) | ⟨_, _⟩) | ⟨_, _⟩ <;> omega

/-- Any `RWConfined R W` step whose write set `W` is disjoint from `rt₂.ownedSet` preserves
`rt₂.MemRep tr₂` (without requiring `rt₂.Valid` beyond `0 < rt₂.w`). -/
theorem BufRt.other_memRep {α : Type} {rt₂ : BufRt} {tr₂ : BufTrie} {R W : Set ℕ}
    {s : Memory.State} {p : Memory.Prog α} (hw : 0 < rt₂.w)
    (hdisj : Disjoint W rt₂.ownedSet) (hrw : Memory.RWConfined R W s p)
    (hrep : rt₂.MemRep tr₂ s.mem) :
    rt₂.MemRep tr₂ ((Memory.spec 0).clientState s p).mem :=
  hrep.congr hw fun _ ha => hrw.mem_eq_of_not_mem (Set.disjoint_right.mp hdisj ha)

/-- `rt.MemRep emptyBufTrie mem` holds once `1 ≤ rt.maxNodes`, `nodeAlloc = 1`, `itemAlloc = 0`,
every child-table slot reads `0`, and root metadata slot `2` (`nodeLeafItem 0`) reads `0`. -/
theorem BufRt.memRep_empty {rt : BufRt} {mem : ℕ → ℕ} (hmn : 1 ≤ rt.maxNodes)
    (hna : mem (rt.base + rt.hdrNA) = 1) (hia : mem (rt.base + rt.hdrIA) = 0)
    (hch : ∀ idx < rt.childEntries,
      BitPackedArray.readPacked (rt.base + rt.offChild) rt.gBits rt.w mem idx = 0)
    (hmeta : rt.rdMeta mem 2 = 0) :
    rt.MemRep emptyBufTrie mem :=
  ⟨hmn, Nat.zero_le _, hna, hia,
    fun _ hu _ hch' => hch _ (mul_add_lt_mul_bound hu hch'),
    fun _ h1 h2 => absurd h1 (Nat.not_le.mpr h2),
    fun _ hu => by
      obtain rfl := Nat.lt_one_iff.mp hu
      exact ⟨hmeta, fun h => absurd rfl h⟩,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem trieOffsets (c U V w n_max : ℕ) :
    32 ≤ offTrieChild0 c U V w n_max ∧
    offTrieChild1 c U V w n_max =
      offTrieChild0 c U V w n_max +
        BitPackedArray.packedWords (trieChildEntriesWhp c n_max)
          (SuccinctBucket.globalPtrBits n_max) w ∧
    offTrieMeta0 c U V w n_max =
      offTrieChild1 c U V w n_max +
        BitPackedArray.packedWords (trieChildEntriesWhp c n_max)
          (SuccinctBucket.globalPtrBits n_max) w ∧
    offTrieMeta1 c U V w n_max =
      offTrieMeta0 c U V w n_max +
        BitPackedArray.packedWords (6 * maxTrieNodesWhp c n_max)
          (SuccinctBucket.globalPtrBits n_max) w ∧
    offTrieItems0 c U V w n_max =
      offTrieMeta1 c U V w n_max +
        BitPackedArray.packedWords (6 * maxTrieNodesWhp c n_max)
          (SuccinctBucket.globalPtrBits n_max) w ∧
    offTrieItems1 c U V w n_max =
      offTrieItems0 c U V w n_max +
        BitPackedArray.packedWords (6 * qEpochWhp n_max + 6)
          (SuccinctBucket.globalPtrBits n_max) w ∧
    offTrieItems1 c U V w n_max +
        BitPackedArray.packedWords (6 * qEpochWhp n_max + 6)
          (SuccinctBucket.globalPtrBits n_max) w =
      largeSpaceWhp c U V w n_max := by
  obtain ⟨h0, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21⟩ := largeOffsetChain c U V w n_max
  refine ⟨?_, h16, h17, h18, h19, h20, h21⟩
  have hle : offHashBkt ≤ offTrieChild0 c U V w n_max := by
    rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    simp only [Nat.add_assoc]
    exact Nat.le_add_right _ _
  exact h0 ▸ hle

/-- `BufEpFrame` preserves every word before `offTrieChild0` (except `hdrNA(ep)` and `hdrIA(ep)`)
and every word at or above `base + largeSpaceWhp`. -/
theorem BufEpFrame.mem_outside {base c U V w n_max ep a : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hep : ep = 0 ∨ ep = 1) (hf : BufEpFrame base c U V w n_max ep m₁ m₂)
    (ha : (a < base + offTrieChild0 c U V w n_max ∧
            a ≠ base + (mkBufRt c U V w n_max base ep).hdrNA ∧
            a ≠ base + (mkBufRt c U V w n_max base ep).hdrIA) ∨
          base + largeSpaceWhp c U V w n_max ≤ a) :
    m₂ a = m₁ a := by
  obtain ⟨h32, hc1, hm0, hm1, hi0, hi1, htot⟩ := trieOffsets c U V w n_max
  rcases hep with rfl | rfl <;>
    (have h1 := hf.1 a
     dsimp only [BufEpFrame, mkBufRt, hdrBuf0NodeAlloc, hdrBuf0ItemAlloc, hdrBuf1NodeAlloc,
       hdrBuf1ItemAlloc] at ha h1
     simp only [↓reduceIte, Nat.one_ne_zero] at ha h1
     generalize offTrieChild0 c U V w n_max = c0, offTrieChild1 c U V w n_max = c1,
       offTrieMeta0 c U V w n_max = m0, offTrieMeta1 c U V w n_max = m1,
       offTrieItems0 c U V w n_max = i0, offTrieItems1 c U V w n_max = i1,
       largeSpaceWhp c U V w n_max = tot,
       BitPackedArray.packedWords (trieChildEntriesWhp c n_max)
         (SuccinctBucket.globalPtrBits n_max) w = wc,
       BitPackedArray.packedWords (6 * maxTrieNodesWhp c n_max)
         (SuccinctBucket.globalPtrBits n_max) w = wm,
       BitPackedArray.packedWords (6 * qEpochWhp n_max + 6)
         (SuccinctBucket.globalPtrBits n_max) w = wi at *
     exact h1 (by omega) (by omega) (by omega) (by omega) (by omega))

/-- `BufEpFrame` on `ep` preserves `BufTrieMemRep` on the opposite buffer `1 - ep`. -/
theorem BufEpFrame.other_bufTrieMemRep {base c U V w n_max ep : ℕ} {tr : BufTrie}
    {m₁ m₂ : ℕ → ℕ} (hw : 0 < w) (hep : ep = 0 ∨ ep = 1)
    (hf : BufEpFrame base c U V w n_max ep m₁ m₂)
    (hrep : BufTrieMemRep base c U V w n_max (1 - ep) tr m₁) :
    BufTrieMemRep base c U V w n_max (1 - ep) tr m₂ := by
  obtain ⟨h32, hc1, hm0, hm1, hi0, hi1, _⟩ := trieOffsets c U V w n_max
  refine mkBufRt_memRep_iff.mpr ((mkBufRt_memRep_iff.mp hrep).congr hw fun a ha => ?_)
  unfold BufRt.ownedSet BufRt.hdrSet BufRt.childSet BufRt.metaSet BufRt.itemsSet BufRt.seg at ha
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico] at ha
  have h1 := hf.1 a
  rcases hep with rfl | rfl <;>
    (simp only [Nat.sub_zero, Nat.sub_self] at ha
     dsimp only [BufEpFrame, mkBufRt, BufRt.childEntries, BufRt.metaEntries, BufRt.itemsEntries,
       hdrBuf0NodeAlloc, hdrBuf0ItemAlloc, hdrBuf1NodeAlloc, hdrBuf1ItemAlloc] at ha h1
     simp only [↓reduceIte, Nat.one_ne_zero] at ha h1
     change (((_ ∨ _) ∨
       (base + _ ≤ a ∧
         a < base + _ + BitPackedArray.packedWords (trieChildEntriesWhp c n_max) _ _)) ∨
       _) ∨ _ at ha
     generalize offTrieChild0 c U V w n_max = c0, offTrieChild1 c U V w n_max = c1,
       offTrieMeta0 c U V w n_max = m0, offTrieMeta1 c U V w n_max = m1,
       offTrieItems0 c U V w n_max = i0, offTrieItems1 c U V w n_max = i1,
       BitPackedArray.packedWords (trieChildEntriesWhp c n_max)
         (SuccinctBucket.globalPtrBits n_max) w = wc,
       BitPackedArray.packedWords (6 * maxTrieNodesWhp c n_max)
         (SuccinctBucket.globalPtrBits n_max) w = wm,
       BitPackedArray.packedWords (6 * qEpochWhp n_max + 6)
         (SuccinctBucket.globalPtrBits n_max) w = wi at *
     exact h1 (by omega) (by omega) (by omega) (by omega) (by omega))

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
