/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Rt

/-!
# Opposite-Buffer and Static `BufEpFrame` Preservation Laws

Establishes `disjoint_hcm_items`, `BufRt.other_memRep` for disjoint in-place `BufRt` buffers,
and the static `BufEpFrame` preservation laws `BufEpFrame.mem_outside` and
`BufEpFrame.other_bufTrieMemRep`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.disjoint_hcm_items`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufRt.other_memRep`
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

/-- `BufEpFrame` preserves every word before `offTrieChild0` (except `hdrNA(ep)` and `hdrIA(ep)`)
and every word at or above `base + largeSpaceWhp`. -/
theorem BufEpFrame.mem_outside {base c U V w n_max ep a : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hep : ep = 0 ∨ ep = 1) (hf : BufEpFrame base c U V w n_max ep m₁ m₂)
    (ha : (a < base + offTrieChild0 c U V w n_max ∧
            a ≠ base + (mkBufRt c U V w n_max base ep).hdrNA ∧
            a ≠ base + (mkBufRt c U V w n_max base ep).hdrIA) ∨
          base + largeSpaceWhp c U V w n_max ≤ a) :
    m₂ a = m₁ a := by
  have hch := largeOffsetChain c U V w n_max
  rcases hep with rfl | rfl <;>
    (dsimp only [mkBufRt, hdrBuf0NodeAlloc, hdrBuf0ItemAlloc, hdrBuf1NodeAlloc,
       hdrBuf1ItemAlloc] at ha ⊢
     simp only [↓reduceIte, Nat.one_ne_zero] at ha ⊢
     exact hf.1 a
       (by
         dsimp [mkBufRt, hdrBuf0NodeAlloc, hdrBuf1NodeAlloc]
         omega)
       (by
         dsimp [mkBufRt, hdrBuf0ItemAlloc, hdrBuf1ItemAlloc]
         omega)
       (by
         dsimp [mkBufRt]
         omega)
       (by
         dsimp [mkBufRt]
         omega)
       (by
         dsimp [mkBufRt]
         omega))

/-- `BufEpFrame` on `ep` preserves `BufTrieMemRep` on the opposite buffer `1 - ep`. -/
theorem BufEpFrame.other_bufTrieMemRep {base c U V w n_max ep : ℕ} {tr : BufTrie}
    {m₁ m₂ : ℕ → ℕ} (hw : 0 < w) (hep : ep = 0 ∨ ep = 1)
    (hf : BufEpFrame base c U V w n_max ep m₁ m₂)
    (hrep : BufTrieMemRep base c U V w n_max (1 - ep) tr m₁) :
    BufTrieMemRep base c U V w n_max (1 - ep) tr m₂ := by
  have hch := largeOffsetChain c U V w n_max
  dsimp only [trieChildEntriesWhp] at hch
  refine mkBufRt_memRep_iff.mpr ((mkBufRt_memRep_iff.mp hrep).congr hw fun a ha => ?_)
  unfold BufRt.ownedSet BufRt.hdrSet BufRt.childSet BufRt.metaSet BufRt.itemsSet BufRt.seg at ha
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico] at ha
  rcases hep with rfl | rfl
  · simp only [Nat.sub_zero] at ha
    dsimp only [mkBufRt, BufRt.childEntries, BufRt.metaEntries, BufRt.itemsEntries,
      hdrBuf0NodeAlloc, hdrBuf0ItemAlloc, hdrBuf1NodeAlloc, hdrBuf1ItemAlloc,
      trieChildEntriesWhp] at ha
    simp only [Nat.one_ne_zero, ↓reduceIte] at ha
    refine hf.1 a ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [mkBufRt, hdrBuf0NodeAlloc, hdrBuf0ItemAlloc, hdrBuf1NodeAlloc, hdrBuf1ItemAlloc,
         trieChildEntriesWhp]
       simp only [↓reduceIte]
       omega)
  · simp only [Nat.sub_self] at ha
    dsimp only [mkBufRt, BufRt.childEntries, BufRt.metaEntries, BufRt.itemsEntries,
      hdrBuf0NodeAlloc, hdrBuf0ItemAlloc, hdrBuf1NodeAlloc, hdrBuf1ItemAlloc,
      trieChildEntriesWhp] at ha
    simp only [↓reduceIte] at ha
    refine hf.1 a ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [mkBufRt, hdrBuf0NodeAlloc, hdrBuf0ItemAlloc, hdrBuf1NodeAlloc, hdrBuf1ItemAlloc,
         trieChildEntriesWhp]
       simp only [Nat.one_ne_zero, ↓reduceIte]
       omega)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
