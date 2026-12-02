/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Rt
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Helpers

/-!
# External Word & Opposite-Buffer Preservation Laws for `BufEpFrame`

Establishes `BufEpFrame.mem_outside` and `BufEpFrame.other_bufTrieMemRep`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufEpFrame.mem_outside`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufEpFrame.other_bufTrieMemRep`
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

/-- `BufEpFrame` preserves every word before `offTrieChild0` (except `hdrNA(ep)` and `hdrIA(ep)`)
and every word at or above `base + largeSpaceWhp`. -/
theorem BufEpFrame.mem_outside {base c U V w n_max ep a : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hep : ep = 0 ∨ ep = 1) (hf : BufEpFrame base c U V w n_max ep m₁ m₂)
    (ha : (a < base + offTrieChild0 c U V w n_max ∧
            a ≠ base + brHdrNA (mkBufRt c U V w n_max base ep) ∧
            a ≠ base + brHdrIA (mkBufRt c U V w n_max base ep)) ∨
          base + largeSpaceWhp c U V w n_max ≤ a) :
    m₂ a = m₁ a := by
  obtain ⟨-, -, hc_seg, hm_seg, hi_seg⟩ := rt_seg_le c U V w n_max base ep hep
  have hch := largeOffsetChain c U V w n_max
  rcases hep with rfl | rfl <;>
    (dsimp only [mkBufRt, brHdrNA, brHdrIA, brOffChild, brOffMeta, brOffItems,
       hdrBuf0NodeAlloc, hdrBuf0ItemAlloc, hdrBuf1NodeAlloc, hdrBuf1ItemAlloc]
       at ha hc_seg hm_seg hi_seg ⊢
     simp only [↓reduceIte, Nat.one_ne_zero] at ha hc_seg hm_seg hi_seg
     exact hf.1 a
       (by dsimp [mkBufRt, brHdrNA, hdrBuf0NodeAlloc, hdrBuf1NodeAlloc]; omega)
       (by dsimp [mkBufRt, brHdrIA, hdrBuf0ItemAlloc, hdrBuf1ItemAlloc]; omega)
       (by dsimp [mkBufRt, brOffChild]; omega)
       (by dsimp [mkBufRt, brOffMeta]; omega)
       (by dsimp [mkBufRt, brOffItems]; omega))

/-- `BufEpFrame` on `ep` preserves `BufTrieMemRep` on the opposite buffer `1 - ep`. -/
theorem BufEpFrame.other_bufTrieMemRep {base c U V w n_max ep : ℕ} {tr : BufTrie}
    {m₁ m₂ : ℕ → ℕ} (hw : 0 < w) (hep : ep = 0 ∨ ep = 1)
    (hf : BufEpFrame base c U V w n_max ep m₁ m₂)
    (hrep : BufTrieMemRep base c U V w n_max (1 - ep) tr m₁) :
    BufTrieMemRep base c U V w n_max (1 - ep) tr m₂ := by
  have hoff := largeOffsetChain c U V w n_max
  obtain ⟨hna, hia, hhdr_na, hhdr_ia, hch, hpar, hleaf, hitems⟩ := bufTrieMemRep_iff_rt.mp hrep
  set rt' := mkBufRt c U V w n_max base (1 - ep)
  have hmem_hdr : ∀ hOff : ℕ, hOff = brHdrNA rt' ∨ hOff = brHdrIA rt' →
      m₂ (base + hOff) = m₁ (base + hOff) := by
    intro hOff hh
    rcases hep with rfl | rfl <;>
    · rcases hh with rfl | rfl <;>
        exact hf.mem_outside (by simp) (Or.inl
          ⟨by dsimp [rt', mkBufRt, brHdrNA, brHdrIA, hdrBuf0NodeAlloc, hdrBuf0ItemAlloc,
                hdrBuf1NodeAlloc, hdrBuf1ItemAlloc]; omega,
           by dsimp [rt', mkBufRt, brHdrNA, brHdrIA, hdrBuf0NodeAlloc, hdrBuf0ItemAlloc,
                hdrBuf1NodeAlloc, hdrBuf1ItemAlloc]; omega,
           by dsimp [rt', mkBufRt, brHdrNA, brHdrIA, hdrBuf0NodeAlloc, hdrBuf0ItemAlloc,
                hdrBuf1NodeAlloc, hdrBuf1ItemAlloc]; omega⟩)
  have hmem_seg : ∀ off len : ℕ,
      (off = brOffChild rt' ∧
        len = packedWords (trieChildEntriesWhp c n_max) (globalPtrBits n_max) w) ∨
      (off = brOffMeta rt' ∧
        len = packedWords (6 * maxTrieNodesWhp c n_max) (globalPtrBits n_max) w) ∨
      (off = brOffItems rt' ∧
        len = packedWords (6 * qEpochWhp n_max + 6) (globalPtrBits n_max) w) →
      ∀ a, base + off ≤ a ∧ a < base + off + len → m₂ a = m₁ a := by
    intro off len hseg a ⟨h1, h2⟩
    rcases hep with rfl | rfl <;> rcases hseg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact hf.1 a
        (by dsimp [rt', mkBufRt, brHdrNA, brOffChild, brOffMeta, brOffItems,
              hdrBuf0NodeAlloc, hdrBuf1NodeAlloc] at h1 ⊢; omega)
        (by dsimp [rt', mkBufRt, brHdrIA, brOffChild, brOffMeta, brOffItems,
              hdrBuf0ItemAlloc, hdrBuf1ItemAlloc] at h1 ⊢; omega)
        (by dsimp [rt', mkBufRt, brOffChild, brOffMeta, brOffItems] at h1 h2 ⊢; omega)
        (by dsimp [rt', mkBufRt, brOffChild, brOffMeta, brOffItems] at h1 h2 ⊢; omega)
        (by dsimp [rt', mkBufRt, brOffChild, brOffMeta, brOffItems] at h1 h2 ⊢; omega)
  have hmem_c := hmem_seg _ _ (Or.inl ⟨rfl, rfl⟩)
  have hmem_m := hmem_seg _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hmem_i := hmem_seg _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))
  refine bufTrieMemRep_iff_rt.mpr ⟨hna, hia,
    (hmem_hdr _ (Or.inl rfl)).trans hhdr_na,
    (hmem_hdr _ (Or.inr rfl)).trans hhdr_ia,
    fun u hu ch hch_lt =>
      (readPacked_congr hw (hidx := mul_add_lt_mul_bound hu hch_lt) hmem_c).trans
        (hch u hu ch hch_lt),
    fun u hu1 hu =>
      ⟨(readPacked_congr hw (hidx := show 4 * u + 0 < 6 * maxTrieNodesWhp c n_max by omega)
          hmem_m).trans (hpar u hu1 hu).1,
       (readPacked_congr hw (hidx := show 4 * u + 1 < 6 * maxTrieNodesWhp c n_max by omega)
          hmem_m).trans (hpar u hu1 hu).2⟩,
    fun u hu =>
      ⟨(readPacked_congr hw (hidx := show 4 * u + 2 < 6 * maxTrieNodesWhp c n_max by omega)
          hmem_m).trans (hleaf u hu).1,
       fun hnz =>
         (readPacked_congr hw (hidx := show 4 * u + 3 < 6 * maxTrieNodesWhp c n_max by omega)
            hmem_m).trans ((hleaf u hu).2 hnz)⟩,
    fun id hid =>
      ⟨(readPacked_congr hw (hidx := show id < 6 * qEpochWhp n_max + 6 by omega)
          hmem_i).trans (hitems id hid).1,
       (readPacked_congr hw (hidx := show qEpochWhp n_max + id < 6 * qEpochWhp n_max + 6 by omega)
          hmem_i).trans (hitems id hid).2.1,
       (readPacked_congr hw (hidx :=
          show 2 * qEpochWhp n_max + id < 6 * qEpochWhp n_max + 6 by omega)
          hmem_i).trans (hitems id hid).2.2⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
