/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRead
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.BitSlice
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Ring

/-!
# Swap-Compacted Dynamic `VarBitArray` Removal and Page-Pool Subroutines

Implements the `O(1)` Word-RAM page-slice access helpers (`vbaReadSliceGenProg`,
`vbaWriteSliceGenProg`), global/local free-page pool leaf recycling routines
(`vbaFreeGlobalPageGenProg`, `vbaRecycleTailLocalGenProg`), and the full swap-compacted entry
removal pipeline (`vbaReadTailInfoGenProg`, `vbaSwapAndClearScGenProg`,
`vbaFinishRemoveClassGenProg`, `vbaRemoveCoreGenProg`) with `word_enc_structure` register
encodings and frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) compilation certificates.

## Main definitions

* `VBAPageSliceLoc`, `vbaPageSliceLocWords`, `VBAPageSlicePre`, `vbaReadSliceGenProg`,
  `vbaWriteSliceGenProg`: six-word paged `SlotMeta` slice descriptor and `PageSlice`/`BitSlice`
  wrappers.
* `VBAFreeGlobalInput`, `vbaFreeGlobalWords`, `VBAFreeGlobalPre`, `vbaFreeGlobalPageGenProg`,
  `VBARecycleTailInput`, `vbaRecycleTailWords`, `VBARecycleTailPre`, `vbaRecycleTailLocalGenProg`:
  global and per-cubby local free-page recycling leaves.
* `VBACubbyClassInput`, `vbaCubbyClassWords`, `VBACubbyClassPre`, `vbaReadTailInfoGenProg`,
  `VBASwapClearInput`, `vbaSwapClearWords`, `VBASwapClearPre`, `vbaSwapAndClearScGenProg`,
  `VBAFinishRemoveInput`, `vbaFinishRemoveWords`, `VBAFinishRemovePre`,
  `vbaFinishRemoveClassGenProg`: modular swap-compact removal building blocks.
* `VBARemoveInput`, `vbaRemoveWords`, `VBARemovePre`, `vbaRemoveCoreGenProg`: top-level `O(1)`
  sub-chunk removal subroutine.

## Main results

* `realizesBounded_vbaReadSliceGen`, `realizesBounded_vbaWriteSliceGen`: `RealizesBounded .exact`
  certificates for paged `SlotMeta` bit-slice read/write wrappers.
* `realizesBounded_vbaRemoveCoreGen`: uniform width-free `RealizesBounded .exact` compilation
  certificate for `vbaRemoveCoreGenProg`.

## Implementation notes

* `vbaFreeGlobalPageGenProg` operates on raw bit-slices at bit `0` of `vbaPageBits ell`-bit
  `SlotMeta` pages and `vbaRecycleTailLocalGenProg` packs `prevLoc` (`4 * ell` bits) and
  `nextFreeLoc` (`5 * ell` bits) inside `10 * ell`-bit `Aux1` words, so neither maps directly
  onto `IntrusiveDListPool`'s standalone `PackedArray` operations.
* An inline checked `private example` inhabits `VBARemoveInput`, `VBARemovePre`, and
  `realizesBounded_vbaRemoveCoreGen` on a concrete parameter/memory configuration.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, Sections 4.1–4.2 and 5.1, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Page-Slice Wrappers and Shared Parameter Bounds -/

/-- Six-word page-slice location inside a paged `SlotMeta` region. -/
structure VBAPageSliceLoc where
  /-- Base word address of the paged region (`base + offMeta`). -/
  metaAddr : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Page bit capacity `vbaPageBits ell`. -/
  sPage : ℕ
  /-- Global page index `instIdx * maxPages + gOff`. -/
  gPage : ℕ
  /-- Bit offset inside page `gPage`. -/
  bitOff : ℕ
  /-- Bit width of the slab slice. -/
  slabW : ℕ
deriving Repr, DecidableEq

/-- Explicit `6`-word register encoding of `VBAPageSliceLoc`. -/
word_enc_structure vbaPageSliceLocWords : VBAPageSliceLoc where
  metaAddr : wordWords, w : wordWords, sPage : wordWords,
  gPage : wordWords, bitOff : wordWords, slabW : wordWords

/-- Frontier-bounded safety domain for `vbaReadSliceGenProg` and `vbaWriteSliceGenProg`. -/
@[expose] def VBAPageSlicePre (w : ℕ) (d : VBAPageSliceLoc) (s : Memory.State) : Prop :=
  d.w = w ∧ 2 ≤ w ∧ d.slabW ≤ w ∧ d.bitOff ≤ d.sPage ∧
    Fits w (pageSliceWordOff w d.sPage d.gPage d.bitOff) ∧
    d.metaAddr + pageSliceWordOff w d.sPage d.gPage d.bitOff + 1 < s.frontier

/-- Read the `d.slabW`-bit slice at `(d.gPage, d.bitOff)` from paged region `d.metaAddr`. -/
def vbaReadSliceGenProg (d : VBAPageSliceLoc) : Memory.Prog ℕ := do
  let addr ← pageSliceAddrProg ((d.metaAddr, (d.sPage, d.gPage)), (d.bitOff, (d.slabW, d.w)))
  readBitSliceGenProg ((addr.base, (addr.pageWordOff, addr.bitInPage)), (addr.width, addr.w))

/-- `vbaReadSliceGenProg` returns the pure `readBitSlice` value at `(d.gPage, d.bitOff)`. -/
theorem clientResult_vbaReadSliceGenProg (d : VBAPageSliceLoc) (s : Memory.State) :
    (Memory.spec 0).clientResult s (vbaReadSliceGenProg d) =
      readBitSlice d.metaAddr (pageSliceWordOff d.w d.sPage d.gPage d.bitOff)
        (pageSliceBitOff d.w d.sPage d.gPage d.bitOff) d.slabW d.w s.mem := by
  unfold vbaReadSliceGenProg
  rw [(Memory.spec 0).clientResult_bind, clientState_pageSliceAddrProg,
    clientResult_pageSliceAddrProg, clientResult_readBitSliceGenProg]

/-- `vbaReadSliceGenProg` leaves the memory state unchanged. -/
theorem clientState_vbaReadSliceGenProg (d : VBAPageSliceLoc) (s : Memory.State) :
    (Memory.spec 0).clientState s (vbaReadSliceGenProg d) = s := by
  unfold vbaReadSliceGenProg
  rw [(Memory.spec 0).clientState_bind, clientState_pageSliceAddrProg,
    clientResult_pageSliceAddrProg, clientState_readBitSliceGenProg]

/-- `vbaReadSliceGenProg` issues `2` memory operations. -/
theorem memoryCost_vbaReadSliceGenProg (d : VBAPageSliceLoc) (s : Memory.State) :
    memoryCost (vbaReadSliceGenProg d) s = 2 := by
  unfold vbaReadSliceGenProg
  rw [memoryCost_bind', clientState_pageSliceAddrProg, clientResult_pageSliceAddrProg,
    memoryCost_readBitSliceGenProg]
  rfl

/-- Frontier-bounded `RealizesBounded .exact` certificate for `vbaReadSliceGenProg`. -/
theorem realizesBounded_vbaReadSliceGen :
    RealizesBounded .exact vbaReadSliceGenProg vbaPageSliceLocWords
      (WordEncoding.encode (α := ℕ)) VBAPageSlicePre (fun _ _ => 0) := by
  realize [realizesBounded_pageSliceAddr, realizesBounded_readBitSliceGen]
  all_goals (
    obtain ⟨hwEq, hw2, hslab, _, hfit, hfr⟩ := h
    subst hwEq
    try rw [clientResult_pageSliceAddrProg]
    try rw [clientState_pageSliceAddrProg]
    have hw : 0 < d.w := by omega
    first
      | exact ⟨rfl, hw2, hfit⟩
      | exact ⟨hw, rfl, hslab,
          (pageSliceBitOff_eq_mod hw d.sPage d.gPage d.bitOff).symm ▸
            Nat.mod_lt _ hw, hfr⟩)

attribute [irreducible] vbaReadSliceGenProg

/-- Write `d.2` into the `d.1.slabW`-bit slice at `(d.1.gPage, d.1.bitOff)` in `d.1.metaAddr`. -/
def vbaWriteSliceGenProg (d : VBAPageSliceLoc × ℕ) : Memory.Prog Unit := do
  let loc := d.1
  let addr ← pageSliceAddrProg
    ((loc.metaAddr, (loc.sPage, loc.gPage)), (loc.bitOff, (loc.slabW, loc.w)))
  writeBitSliceGenProg
    (((addr.base, (addr.pageWordOff, addr.bitInPage)), (addr.width, addr.w)), d.2)

/-- `vbaWriteSliceGenProg` returns `()`. -/
theorem clientResult_vbaWriteSliceGenProg (d : VBAPageSliceLoc × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (vbaWriteSliceGenProg d) = () := by
  unfold vbaWriteSliceGenProg
  dsimp only

/-- `vbaWriteSliceGenProg` updates memory via `writeBitSlice` and preserves `s.frontier`. -/
theorem clientState_vbaWriteSliceGenProg (d : VBAPageSliceLoc × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (vbaWriteSliceGenProg d) =
      { mem := writeBitSlice d.1.metaAddr (pageSliceWordOff d.1.w d.1.sPage d.1.gPage d.1.bitOff)
          (pageSliceBitOff d.1.w d.1.sPage d.1.gPage d.1.bitOff) d.1.slabW d.1.w s.mem d.2
        frontier := s.frontier } := by
  unfold vbaWriteSliceGenProg
  dsimp only
  rw [(Memory.spec 0).clientState_bind, clientState_pageSliceAddrProg,
    clientResult_pageSliceAddrProg, clientState_writeBitSliceGenProg]

/-- `vbaWriteSliceGenProg` issues `4` memory operations. -/
theorem memoryCost_vbaWriteSliceGenProg (d : VBAPageSliceLoc × ℕ) (s : Memory.State) :
    memoryCost (vbaWriteSliceGenProg d) s = 4 := by
  unfold vbaWriteSliceGenProg
  rw [memoryCost_bind', clientState_pageSliceAddrProg, clientResult_pageSliceAddrProg,
    memoryCost_writeBitSliceGenProg]
  rfl

/-- Frontier-bounded `RealizesBounded .exact` certificate for `vbaWriteSliceGenProg`. -/
theorem realizesBounded_vbaWriteSliceGen :
    RealizesBounded .exact vbaWriteSliceGenProg
      (appendWords vbaPageSliceLocWords wordWords) (WordEncoding.encode (α := Unit))
      (fun w p s => VBAPageSlicePre w p.1 s) (fun _ _ => 0) := by
  realize [realizesBounded_pageSliceAddr, realizesBounded_writeBitSliceGen]
  all_goals (
    obtain ⟨hwEq, hw2, hslab, _, hfit, hfr⟩ := h
    subst hwEq
    try rw [clientResult_pageSliceAddrProg]
    try rw [clientState_pageSliceAddrProg]
    have hw : 0 < d.1.w := by omega
    first
      | exact ⟨rfl, hw2, hfit⟩
      | exact ⟨hw, rfl, hslab,
          (pageSliceBitOff_eq_mod hw d.1.sPage d.1.gPage d.1.bitOff).symm ▸
            Nat.mod_lt _ hw, hfr⟩)

attribute [irreducible] vbaWriteSliceGenProg

private theorem vbaSlabBits_lt_ell_raw {ell b c : ℕ}
    (hell65 : 65 ≤ ell) (hb_pow : b ≤ 2 ^ ell / 64) (hc : c ≤ b / 16 + 1) :
    40 * c + 6 * ell < 2 ^ ell :=
  vbaSlabBits_lt_two_pow_ell
    (vp :=
      { frp :=
          { w := 0, base := 0, offPop := 0, offSel := 0, offKick := 0,
            b := b, powB := 0, powBHalf := 0 }
        G := 0, ell := ell, numCubbies := 0, offAux := 0,
        regWords := 0, offMeta := 0, instIdx := 0, maxPages := 0 })
    hell65 hb_pow hc

private theorem vbaPool_bounds {w b ell numCubbies instIdx maxPages base offMeta : ℕ}
    (hell65 : 65 ≤ ell) (h64e : 64 * ell < b) (h64b : 64 * b < w)
    (hb_pow : b ≤ 2 ^ ell / 64) (hiI : instIdx < 4) (hmP : maxPages + 1 < 2 ^ (64 * b))
    (hcub : (numCubbies + 1) * 2 ^ (6 * ell) < 2 ^ w)
    (hfM : Fits w (base + offMeta + (((instIdx + 1) * maxPages) * vbaPageBits ell) / w + 2)) :
    2 ≤ w ∧ 64 * ell < w ∧ vbaPageBits ell < 2 ^ w ∧
      2 * vbaPLocal ell < 2 ^ w ∧ 2 ^ (6 * ell) < 2 ^ w ∧
      (instIdx + 1) * maxPages < 2 ^ w ∧
      numCubbies * (2 * vbaPLocal ell) < 2 ^ w ∧
      numCubbies * vbaPLocal ell < 2 ^ w ∧
      2 * 2 ^ (10 * ell) ≤ 2 ^ w := by
  have hfitM : base + offMeta + (((instIdx + 1) * maxPages) * vbaPageBits ell) / w + 2 < 2 ^ w :=
    hfM
  have h6ell : 2 ^ (6 * ell) < 2 ^ w := by stride_omega
  have hpg : vbaPageBits ell < 2 ^ w := by
    unfold vbaPageBits
    stride_omega
  have h2pl : 2 * vbaPLocal ell < 2 ^ w := by
    unfold vbaPLocal
    stride_omega
  have hm_lt : (instIdx + 1) * maxPages < 2 ^ w := by
    rcases le_or_gt w (vbaPageBits ell) with hws | hsw
    · have h1 : (instIdx + 1) * maxPages ≤
          ((instIdx + 1) * maxPages * vbaPageBits ell) / w :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.mul_le_mul_left _ hws)
      omega
    · have h4m : (instIdx + 1) * maxPages < 2 ^ (64 * b + 2) := by
        rw [Nat.pow_add, show (2 ^ 2 : ℕ) = 4 by decide]
        have hle : (instIdx + 1) * maxPages ≤ 4 * maxPages := Nat.mul_le_mul_right maxPages hiI
        omega
      have h3e : 2 ^ (3 * ell) ≤ w := by
        unfold vbaPageBits at hsw
        omega
      have hbw : 64 * b + 2 ≤ w := by
        have h4 : 4 ≤ 2 ^ ell := by
          have : 4 ≤ 2 ^ 2 := by decide
          stride_omega
        have : 2 * 2 ^ ell ≤ 2 ^ (3 * ell) := by stride_omega
        omega
      exact h4m.trans_le (Nat.pow_le_pow_right Nat.two_pos hbw)
  have hn1 : numCubbies * (2 * vbaPLocal ell) < 2 ^ w := by
    unfold vbaPLocal
    have hle : 2 * 2 ^ (4 * ell) ≤ 2 ^ (6 * ell) := by stride_omega
    exact ((Nat.mul_le_mul_left numCubbies hle).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ numCubbies))).trans_lt hcub
  have hn2 : numCubbies * vbaPLocal ell < 2 ^ w := by
    unfold vbaPLocal at hn1 ⊢
    stride_omega
  have h10w : 2 * 2 ^ (10 * ell) ≤ 2 ^ w := by stride_omega
  exact ⟨by omega, by omega, hpg, h2pl, h6ell, hm_lt, hn1, hn2, h10w⟩

private theorem vbaPage_div_le {instIdx maxPages ell w : ℕ} (g bOff : ℕ)
    (hg : g < maxPages) (hbOff : bOff ≤ vbaPageBits ell) :
    ((instIdx * maxPages + g) * vbaPageBits ell + bOff) / w ≤
      ((instIdx + 1) * maxPages * vbaPageBits ell) / w := by
  refine Nat.div_le_div_right ?_
  calc (instIdx * maxPages + g) * vbaPageBits ell + bOff
      ≤ (instIdx * maxPages + g) * vbaPageBits ell + vbaPageBits ell :=
        Nat.add_le_add_left hbOff _
    _ = (instIdx * maxPages + (g + 1)) * vbaPageBits ell := by ring
    _ ≤ ((instIdx + 1) * maxPages) * vbaPageBits ell := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Nat.add_mul, Nat.one_mul]
        omega

private theorem vbaPageSlicePre_of_fitM {w base offMeta instIdx maxPages ell g bOff slabW : ℕ}
    {s : Memory.State} (hw2 : 2 ≤ w) (hslab : slabW ≤ w) (hg : g < maxPages)
    (hbOff : bOff ≤ vbaPageBits ell)
    (hfitM : Fits w (base + offMeta + (((instIdx + 1) * maxPages) * vbaPageBits ell) / w + 2))
    (hfrM : base + offMeta + (((instIdx + 1) * maxPages) * vbaPageBits ell) / w + 2 ≤
      s.frontier) :
    VBAPageSlicePre w
      ⟨base + offMeta, w, vbaPageBits ell, instIdx * maxPages + g, bOff, slabW⟩ s := by
  have hdiv : pageSliceWordOff w (vbaPageBits ell) (instIdx * maxPages + g) bOff ≤
      (((instIdx + 1) * maxPages) * vbaPageBits ell) / w := by
    rw [pageSliceWordOff_eq_div (by omega)]
    exact vbaPage_div_le g bOff hg hbOff
  refine ⟨rfl, hw2, hslab, hbOff, ?_, ?_⟩
  · fits
  · dsimp only
    omega

private theorem vbaIdx_and_lt {fc nC k : ℕ} (hfc : fc < nC) (x : ℕ) :
    fc * 2 ^ k + (x &&& (2 ^ k - 1)) < nC * 2 ^ k := by
  have hmod : x &&& (2 ^ k - 1) < 2 ^ k :=
    Nat.and_two_pow_sub_one_eq_mod x k ▸ Nat.mod_lt _ (Nat.two_pow_pos k)
  stride_omega

private theorem vbaClsIdx_lt {fc nC ell b c : ℕ}
    (hell65 : 65 ≤ ell) (hb_pow : b ≤ 2 ^ ell / 64) (hfc : fc < nC) (hc : c ≤ b / 16 + 1) :
    fc * (2 * vbaPLocal ell) + 1 + c < nC * (2 * vbaPLocal ell) := by
  have hsb := vbaSlabBits_lt_ell_raw hell65 hb_pow hc
  unfold vbaPLocal
  have h14 : 2 ^ ell ≤ 2 ^ (4 * ell) := by stride_omega
  stride_omega

private theorem vbaCore_shl_lt {x a sh b : ℕ} (hx : x < 2 ^ a) (hab : a + sh ≤ b) :
    x <<< sh < 2 ^ b := by
  rw [Nat.shiftLeft_eq]
  have hpow : 2 ^ (a + sh) ≤ 2 ^ b := Nat.pow_le_pow_right Nat.two_pos hab
  rw [Nat.pow_add] at hpow
  have := Nat.two_pow_pos sh
  stride_omega

private theorem vbaBitOff_lt {ell b w sl c : ℕ} (hell65 : 65 ≤ ell)
    (hb_pow : b ≤ 2 ^ ell / 64) (h6ell_w : 2 ^ (6 * ell) < 2 ^ w)
    (hsl : sl < vbaPageBits ell) (hc : c ≤ b / 16 + 1) :
    sl * (40 * c + 6 * ell) + (40 * c + 6 * ell) < 2 ^ w := by
  have hlt := vbaSlabBits_lt_ell_raw hell65 hb_pow hc
  unfold vbaPageBits at hsl
  have hmul : sl * (40 * c + 6 * ell) + (40 * c + 6 * ell) < 2 ^ (3 * ell) * 2 ^ ell := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos sl)).trans_le
      (Nat.mul_le_mul_right _ hsl)
  exact hmul.trans_le (((Nat.pow_add 2 (3 * ell) ell).symm.trans_le
    (Nat.pow_le_pow_right Nat.two_pos (by omega))).trans h6ell_w.le)

private theorem frontier_le_step {s : Memory.State} {α : Type} {p : Memory.Prog α}
    {n : ℕ} (h : n ≤ s.frontier) : n ≤ ((Memory.spec 0).clientState s p).frontier :=
  h.trans (Memory.frontier_le_clientState (w := 0) s p)

private theorem frontier_lt_step {s : Memory.State} {α : Type} {p : Memory.Prog α}
    {n : ℕ} (h : n < s.frontier) : n < ((Memory.spec 0).clientState s p).frontier :=
  lt_of_lt_of_le h (Memory.frontier_le_clientState (w := 0) s p)

private theorem vbaFit_a0 {w base offAux regWords numCubbies ell G : ℕ}
    (hr0 : packedWords (numCubbies * (2 ^ (6 * ell) / G)) (8 * ell) w ≤ regWords)
    (hfitA : Fits w (base + offAux + 3 * regWords)) :
    Fits w (base + offAux + packedWords (numCubbies * (2 ^ (6 * ell) / G)) (8 * ell) w) := by
  fits

private theorem vbaFit_a1 {w base offAux regWords numCubbies ell : ℕ}
    (hr1 : packedWords (numCubbies * (2 * vbaPLocal ell)) (10 * ell) w ≤ regWords)
    (hfitA : Fits w (base + offAux + 3 * regWords)) :
    Fits w (base + (offAux + regWords) +
      packedWords (numCubbies * (2 * 2 ^ (4 * ell))) (10 * ell) w) := by
  unfold vbaPLocal at hr1
  fits

private theorem vbaFit_a2 {w base offAux regWords numCubbies ell b : ℕ}
    (hr2 : packedWords (numCubbies * vbaPLocal ell) (64 * b) w ≤ regWords)
    (hfitA : Fits w (base + offAux + 3 * regWords)) :
    Fits w (base + (offAux + 2 * regWords) +
      packedWords (numCubbies * 2 ^ (4 * ell)) (64 * b) w) := by
  unfold vbaPLocal at hr2
  fits

private theorem vbaNumSc_lt_w {numCubbies ell G w : ℕ}
    (hcub : (numCubbies + 1) * 2 ^ (6 * ell) < 2 ^ w) :
    numCubbies * (2 ^ (6 * ell) / G) < 2 ^ w :=
  ((Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans_lt hcub

private theorem vbaFc2_lt {fc numCubbies pLocal : ℕ} (hfc : fc < numCubbies) :
    fc * (2 * pLocal) + 2 * pLocal ≤ numCubbies * (2 * pLocal) :=
  (Nat.succ_mul fc (2 * pLocal)).symm.le.trans (Nat.mul_le_mul_right _ hfc)

private theorem vbaInstPage_add_lt {instIdx maxPages p w : ℕ}
    (hp : p < maxPages) (hm : (instIdx + 1) * maxPages < 2 ^ w) :
    instIdx * maxPages + p < 2 ^ w := by
  rw [Nat.succ_mul] at hm
  omega

private theorem vbaSc_div_add_lt {sc k G numCubbies rem : ℕ}
    (hdiv : sc / (1 <<< k / G) < numCubbies) (hrem : rem < 1 <<< k / G) :
    sc / (1 <<< k / G) * (1 <<< k / G) + rem < numCubbies * (2 ^ k / G) := by
  rw [Nat.one_shiftLeft] at *
  exact (Nat.add_lt_add_left hrem _).trans_le
    ((Nat.succ_mul ..).symm.trans_le (Nat.mul_le_mul_right _ hdiv))

private theorem vbaClsIdx_sh_lt {fc nC ell b c : ℕ}
    (hell65 : 65 ≤ ell) (hb_pow : b ≤ 2 ^ ell / 64) (hfc : fc < nC) (hc : c ≤ b / 16 + 1) :
    fc * (2 * (1 <<< (4 * ell))) + 1 + c < nC * (2 * 2 ^ (4 * ell)) := by
  rw [Nat.one_shiftLeft]
  exact vbaClsIdx_lt hell65 hb_pow hfc hc

private theorem vbaMod_div_lt_page {n ell m : ℕ} (hpos : 0 < 1 <<< (3 * ell) / m) :
    n % (1 <<< (3 * ell) / m) < vbaPageBits ell := by
  rw [Nat.one_shiftLeft] at hpos ⊢
  exact (Nat.mod_lt n hpos).trans_le (Nat.div_le_self _ _)

private theorem vbaAnd_sh_lt (k x : ℕ) : x &&& (1 <<< k - 1) < 2 ^ k := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

private theorem vbaIdx_sh_lt {fc nC k : ℕ} (hfc : fc < nC) (x : ℕ) :
    fc * (1 <<< k) + (x &&& (1 <<< k - 1)) < nC * 2 ^ k := by
  rw [Nat.one_shiftLeft]
  exact vbaIdx_and_lt hfc x

private theorem vbaRecycleTail_arith {w base offA1 ell numCubbies regWords : ℕ}
    (hell65 : 65 ≤ ell) (h64e : 64 * ell < w)
    (hcub : (numCubbies + 1) * 2 ^ (6 * ell) < 2 ^ w)
    (hr1 : packedWords (numCubbies * (2 * vbaPLocal ell)) (10 * ell) w ≤ regWords)
    (hfit : Fits w (base + offA1 + regWords)) :
    10 * ell < w ∧ 2 ^ (4 * ell) < 2 ^ (10 * ell) ∧ 2 ^ (5 * ell) < 2 ^ (10 * ell) ∧
      2 ^ (6 * ell) ≤ 2 ^ (10 * ell) ∧ 2 * 2 ^ (10 * ell) ≤ 2 ^ w ∧
      2 ^ (10 * ell) < 2 ^ w ∧ 2 ^ (6 * ell) < 2 ^ w ∧ 2 * 2 ^ (4 * ell) ≤ 2 ^ (6 * ell) ∧
      2 * 2 ^ (4 * ell) < 2 ^ w ∧ numCubbies * (2 * 2 ^ (4 * ell)) < 2 ^ w ∧
      Fits w (base + offA1 + packedWords (numCubbies * (2 * 2 ^ (4 * ell))) (10 * ell) w) := by
  have h6_10 : 2 ^ (6 * ell) ≤ 2 ^ (10 * ell) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have h4_10 : 2 ^ (4 * ell) < 2 ^ (10 * ell) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have h5_10 : 2 ^ (5 * ell) < 2 ^ (10 * ell) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have h2_10 : 2 * 2 ^ (10 * ell) ≤ 2 ^ w :=
    (Nat.pow_succ' (n := 10 * ell)).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have h10_w : 2 ^ (10 * ell) < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have h6_w : 2 ^ (6 * ell) < 2 ^ w := h6_10.trans_lt h10_w
  have h2_4_6 : 2 * 2 ^ (4 * ell) ≤ 2 ^ (6 * ell) :=
    (Nat.pow_succ' (n := 4 * ell)).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have h2pl_w : 2 * 2 ^ (4 * ell) < 2 ^ w := h2_4_6.trans_lt h6_w
  have hn1 : numCubbies * (2 * 2 ^ (4 * ell)) < 2 ^ w :=
    ((Nat.mul_le_mul_left numCubbies h2_4_6).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans_lt hcub
  have hfit_a1 : Fits w (base + offA1 +
      packedWords (numCubbies * (2 * 2 ^ (4 * ell))) (10 * ell) w) := by
    unfold vbaPLocal at hr1
    fits
  exact ⟨by omega, h4_10, h5_10, h6_10, h2_10, h10_w, h6_w, h2_4_6, h2pl_w, hn1, hfit_a1⟩

/-! ## Section 2: Global and Per-Cubby Page-Pool Leaf Subroutines -/

/-- Input record for `vbaFreeGlobalPageGenProg`. -/
structure VBAFreeGlobalInput where
  /-- Word address of the per-instance global free-page list head. -/
  hdrFreeAddr : ℕ
  /-- Base word address of the paged `SlotMeta` region (`base + offMeta`). -/
  metaAddr : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Page bit capacity `vbaPageBits ell`. -/
  sPage : ℕ
  /-- First global page index owned by this instance (`instIdx * maxPages`). -/
  instPageBase : ℕ
  /-- Global page capacity `maxPages` allocated to this instance. -/
  maxPages : ℕ
  /-- Global page pointer width `64 * b`. -/
  ptrBits : ℕ
  /-- Instance-local offset `tailGOff < maxPages` of the global page to free. -/
  tailGOff : ℕ
deriving Repr, DecidableEq

/-- Explicit `8`-word register encoding of `VBAFreeGlobalInput`. -/
word_enc_structure vbaFreeGlobalWords : VBAFreeGlobalInput where
  hdrFreeAddr : wordWords, metaAddr : wordWords, w : wordWords, sPage : wordWords,
  instPageBase : wordWords, maxPages : wordWords, ptrBits : wordWords, tailGOff : wordWords

/-- Frontier-bounded safety domain for `vbaFreeGlobalPageGenProg`. -/
@[expose] def VBAFreeGlobalPre (w : ℕ) (d : VBAFreeGlobalInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 2 ≤ w ∧ d.ptrBits < w ∧ d.ptrBits ≤ d.sPage ∧
    Fits w d.hdrFreeAddr ∧ d.hdrFreeAddr < s.frontier ∧ Fits w (d.instPageBase + d.maxPages) ∧
    ∀ g < d.maxPages, Fits w (pageSliceWordOff w d.sPage (d.instPageBase + g) 0) ∧
      d.metaAddr + pageSliceWordOff w d.sPage (d.instPageBase + g) 0 + 1 < s.frontier

/-- Push freed global page offset `d.tailGOff` onto the global `VarBitArray` free list. -/
def vbaFreeGlobalPageGenProg (d : VBAFreeGlobalInput) : Memory.Prog Unit := do
  if d.tailGOff < d.maxPages ∧ d.ptrBits < d.w ∧ d.ptrBits ≤ d.sPage then
    let globHead ← Memory.read d.hdrFreeAddr
    let maskPtr ← pure ((1 <<< d.ptrBits) - 1)
    let headMasked ← pure (globHead &&& maskPtr)
    let gPage ← pure (d.instPageBase + d.tailGOff)
    let z0 ← pure 0
    vbaWriteSliceGenProg (⟨d.metaAddr, d.w, d.sPage, gPage, z0, d.ptrBits⟩, headMasked)
    let nextHead ← pure (d.tailGOff + 1)
    Memory.write d.hdrFreeAddr nextHead
  else pure ()

private theorem realizesBounded_vbaFreeGlobalPageGen :
    RealizesBounded .exact vbaFreeGlobalPageGenProg vbaFreeGlobalWords
      (WordEncoding.encode (α := Unit)) VBAFreeGlobalPre (fun _ _ => 0) := by
  unfold vbaFreeGlobalPageGenProg
  realize [realizesBounded_vbaWriteSliceGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hw2, hpw, hps, hfHdr, hfrHdr, hfPg, hfMeta⟩ := h
    subst hEq
    have h1_lt : 1 <<< d.ptrBits < 2 ^ d.w := by
      rw [Nat.one_shiftLeft]
      exact Nat.pow_lt_pow_right Nat.one_lt_two hpw
    have h1_le : 1 ≤ 1 <<< d.ptrBits := by
      rw [Nat.one_shiftLeft]
      exact Nat.one_le_two_pow
    have hmask : ∀ x, x &&& (1 <<< d.ptrBits - 1) < 2 ^ d.w := fun x =>
      (vbaAnd_sh_lt d.ptrBits x).trans (Nat.pow_lt_pow_right Nat.one_lt_two hpw)
    have := hmask (s.mem d.hdrFreeAddr)
    have hfHdr_raw : d.hdrFreeAddr < 2 ^ d.w := hfHdr
    have hfPg_raw : d.instPageBase + d.maxPages < 2 ^ d.w := hfPg
    try unfold Fits)
  all_goals try omega
  · obtain ⟨hfit, hfr⟩ := hfMeta d.tailGOff (by omega)
    exact ⟨rfl, hw2, hpw.le, Nat.zero_le _, hfit, hfr⟩

/-- Unfolding equation for `vbaFreeGlobalPageGenProg`. -/
theorem vbaFreeGlobalPageGenProg_eq (d : VBAFreeGlobalInput) :
    vbaFreeGlobalPageGenProg d = (do
      if d.tailGOff < d.maxPages ∧ d.ptrBits < d.w ∧ d.ptrBits ≤ d.sPage then
        let globHead ← Memory.read d.hdrFreeAddr
        let maskPtr ← pure ((1 <<< d.ptrBits) - 1)
        let headMasked ← pure (globHead &&& maskPtr)
        let gPage ← pure (d.instPageBase + d.tailGOff)
        let z0 ← pure 0
        vbaWriteSliceGenProg (⟨d.metaAddr, d.w, d.sPage, gPage, z0, d.ptrBits⟩, headMasked)
        let nextHead ← pure (d.tailGOff + 1)
        Memory.write d.hdrFreeAddr nextHead
      else pure ()) := by
  rfl

attribute [irreducible] vbaFreeGlobalPageGenProg

/-- Input record for `vbaRecycleTailLocalGenProg`. -/
structure VBARecycleTailInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of the `Aux1` packed array (`offAux + regWords`). -/
  offA1 : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- Target cubby index `fc`. -/
  fc : ℕ
  /-- Words per auxiliary region. -/
  regWords : ℕ
  /-- Size class `c`. -/
  c : ℕ
  /-- Decremented active slab count `cnt - 1`. -/
  cntNew : ℕ
  /-- Tail local page ID `tailLoc` to unlink and recycle. -/
  tailLoc : ℕ
deriving Repr, DecidableEq

/-- Explicit `10`-word register encoding of `VBARecycleTailInput`. -/
word_enc_structure vbaRecycleTailWords : VBARecycleTailInput where
  base : wordWords, offA1 : wordWords, ell : wordWords, w : wordWords, numCubbies : wordWords,
  fc : wordWords, regWords : wordWords, c : wordWords, cntNew : wordWords, tailLoc : wordWords

/-- Frontier-bounded safety domain for `vbaRecycleTailLocalGenProg`. -/
@[expose] def VBARecycleTailPre (w : ℕ) (d : VBARecycleTailInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < w ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    Fits w (d.base + d.offA1 + d.regWords) ∧
    d.base + d.offA1 + packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤
      s.frontier

/-- Pop `d.tailLoc` from class `d.c`, push it onto cubby `d.fc`'s local free list, and update
the class count/tail descriptor in `Aux1`. -/
def vbaRecycleTailLocalGenProg (d : VBARecycleTailInput) : Memory.Prog Unit := do
  let e10 ← pure (10 * d.ell)
  if e10 < d.w ∧ d.fc < d.numCubbies then
    let pLocal ← pure (1 <<< (4 * d.ell))
    if d.c < pLocal ∧ 1 + d.c < pLocal ∧ d.cntNew < 1 <<< (6 * d.ell) ∧
        d.tailLoc < pLocal then
      let mask5 ← pure ((1 <<< (5 * d.ell)) - 1)
      let hdrIdx ← pure (d.fc * (2 * pLocal))
      let clsIdx ← pure (hdrIdx + (1 + d.c))
      let metaIdx ← pure (hdrIdx + pLocal + d.tailLoc)
      let metaEntry ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), metaIdx)
      let hdr ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), hdrIdx)
      let prevLoc ← pure (metaEntry &&& (pLocal - 1))
      let newMeta ← pure (prevLoc + ((hdr &&& mask5) <<< (4 * d.ell)))
      let newHdr ← pure ((d.tailLoc + 1) + (((hdr >>> (5 * d.ell)) &&& mask5) <<< (5 * d.ell)))
      writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), metaIdx), newMeta)
      writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), hdrIdx), newHdr)
      if d.cntNew = 0 then
        let z0 ← pure 0
        writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), clsIdx), z0)
      else
        let newCls ← pure (d.cntNew + (prevLoc <<< (6 * d.ell)))
        writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), clsIdx), newCls)
    else pure ()
  else pure ()

private theorem realizesBounded_vbaRecycleTailLocalGen :
    RealizesBounded .exact vbaRecycleTailLocalGenProg vbaRecycleTailWords
      (WordEncoding.encode (α := Unit)) VBARecycleTailPre (fun _ _ => 0) := by
  unfold vbaRecycleTailLocalGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_writePackedGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, hcub_lt, hr1, hfit, hfr⟩ := h
    subst hEq
    obtain ⟨he10_w, h4_10, h5_10, h6_10, h2_10, h10_w, h6_w, h2_4_6, h2pl_w, hn1, hfit_a1⟩ :=
      vbaRecycleTail_arith hell65 h64e hcub_lt hr1 hfit
    have h1_4 : 1 ≤ 2 ^ (4 * d.ell) := Nat.one_le_two_pow
    have h1_5 : 1 ≤ 2 ^ (5 * d.ell) := Nat.one_le_two_pow
    have h1_6 : 1 ≤ 2 ^ (6 * d.ell) := Nat.one_le_two_pow
    have hsh4 : 1 <<< (4 * d.ell) = 2 ^ (4 * d.ell) := Nat.one_shiftLeft _
    have hsh5 : 1 <<< (5 * d.ell) = 2 ^ (5 * d.ell) := Nat.one_shiftLeft _
    have hsh6 : 1 <<< (6 * d.ell) = 2 ^ (6 * d.ell) := Nat.one_shiftLeft _
    have hfit_raw : d.base + d.offA1 + d.regWords < 2 ^ d.w := hfit
    have hfit_a1_raw : d.base + d.offA1 +
        packedWords (d.numCubbies * (2 * 2 ^ (4 * d.ell))) (10 * d.ell) d.w < 2 ^ d.w := hfit_a1
    have h_sh4 : ∀ x, (x &&& (1 <<< (5 * d.ell) - 1)) <<< (4 * d.ell) < 2 ^ (10 * d.ell) :=
      fun x => vbaCore_shl_lt (vbaAnd_sh_lt (5 * d.ell) x) (by omega)
    have h_sh5 : ∀ x, ((x >>> (5 * d.ell)) &&& (1 <<< (5 * d.ell) - 1)) <<< (5 * d.ell) <
        2 ^ (10 * d.ell) := fun x => vbaCore_shl_lt (vbaAnd_sh_lt (5 * d.ell) _) (by omega)
    have h_sh6 : ∀ x, (x &&& (1 <<< (4 * d.ell) - 1)) <<< (6 * d.ell) < 2 ^ (10 * d.ell) :=
      fun x => vbaCore_shl_lt (vbaAnd_sh_lt (4 * d.ell) x) (by omega)
    have h6_lt_10 : 2 ^ (6 * d.ell) < 2 ^ (10 * d.ell) :=
      Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have h4_10_w : 2 ^ (4 * d.ell) + 2 ^ (10 * d.ell) ≤ 2 ^ d.w := by omega
    have h6_10_w : 2 ^ (6 * d.ell) + 2 ^ (10 * d.ell) ≤ 2 ^ d.w := by omega
    try unfold Fits)
  all_goals try omega
  all_goals try (
    have hfc2 := vbaFc2_lt (fc := d.fc) (numCubbies := d.numCubbies) (pLocal := 2 ^ (4 * d.ell))
      (by omega)
    rw [hsh4]
    omega)
  all_goals try (
    refine ⟨d.numCubbies * (2 * 2 ^ (4 * d.ell)), rfl, by omega, by omega, ?_, hfit_a1⟩
    rw [hsh4]
    have hfc1 := vbaFc2_lt (fc := d.fc) (numCubbies := d.numCubbies) (pLocal := 2 ^ (4 * d.ell))
      (by omega)
    omega)
  all_goals first
    | exact Nat.lt_of_lt_of_le (Nat.add_lt_add (vbaAnd_sh_lt (4 * d.ell) _) (h_sh4 _)) h4_10_w
    | exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt
        (by omega : d.tailLoc + 1 ≤ 2 ^ (4 * d.ell)) (h_sh5 _)) h4_10_w
    | exact Nat.lt_of_lt_of_le (Nat.add_lt_add (by omega : d.cntNew < 2 ^ (6 * d.ell)) (h_sh6 _))
        h6_10_w

/-- Unfolding equation for `vbaRecycleTailLocalGenProg`. -/
theorem vbaRecycleTailLocalGenProg_eq (d : VBARecycleTailInput) :
    vbaRecycleTailLocalGenProg d = (do
      let e10 ← pure (10 * d.ell)
      if e10 < d.w ∧ d.fc < d.numCubbies then
        let pLocal ← pure (1 <<< (4 * d.ell))
        if d.c < pLocal ∧ 1 + d.c < pLocal ∧ d.cntNew < 1 <<< (6 * d.ell) ∧
            d.tailLoc < pLocal then
          let mask5 ← pure ((1 <<< (5 * d.ell)) - 1)
          let hdrIdx ← pure (d.fc * (2 * pLocal))
          let clsIdx ← pure (hdrIdx + (1 + d.c))
          let metaIdx ← pure (hdrIdx + pLocal + d.tailLoc)
          let metaEntry ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), metaIdx)
          let hdr ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), hdrIdx)
          let prevLoc ← pure (metaEntry &&& (pLocal - 1))
          let newMeta ← pure (prevLoc + ((hdr &&& mask5) <<< (4 * d.ell)))
          let newHdr ← pure ((d.tailLoc + 1) +
            (((hdr >>> (5 * d.ell)) &&& mask5) <<< (5 * d.ell)))
          writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), metaIdx), newMeta)
          writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), hdrIdx), newHdr)
          if d.cntNew = 0 then
            let z0 ← pure 0
            writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), clsIdx), z0)
          else
            let newCls ← pure (d.cntNew + (prevLoc <<< (6 * d.ell)))
            writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), clsIdx), newCls)
        else pure ()
      else pure ()) := by
  rfl

attribute [irreducible] vbaRecycleTailLocalGenProg

/-! ## Section 3: Swap-Compact `Remove` Pipeline -/

/-- Shared `12`-word `(cubby, class)` input record for `vbaReadTailInfoGenProg`. -/
structure VBACubbyClassInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of the `VarBitArray` auxiliary directory regions. -/
  offAux : ℕ
  /-- Words per auxiliary region. -/
  regWords : ℕ
  /-- Word offset of the global `SlotMeta` page pool. -/
  offMeta : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Four-Russians parameter `b`. -/
  b : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- `VarBitArray` instance index (`< 4`). -/
  instIdx : ℕ
  /-- Global page budget per `VarBitArray` instance. -/
  maxPages : ℕ
  /-- Target cubby index `fc`. -/
  fc : ℕ
  /-- Target size class `c`. -/
  c : ℕ
deriving Repr, DecidableEq

/-- Explicit `12`-word register encoding of `VBACubbyClassInput`. -/
word_enc_structure vbaCubbyClassWords : VBACubbyClassInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, offMeta : wordWords,
  w : wordWords, b : wordWords, ell : wordWords, numCubbies : wordWords,
  instIdx : wordWords, maxPages : wordWords, fc : wordWords, c : wordWords

/-- Frontier-bounded safety domain for `vbaReadTailInfoGenProg`. -/
@[expose] def VBACubbyClassPre (w : ℕ) (d : VBACubbyClassInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.instIdx < 4 ∧ d.maxPages + 1 < 2 ^ (64 * d.b) ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * vbaPLocal d.ell) (64 * d.b) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords) ∧
    Fits w (d.base + d.offMeta +
      (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2) ∧
    d.base + d.offAux + 3 * d.regWords ≤ s.frontier ∧
    d.base + d.offMeta + (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2 ≤
      s.frontier

/-- Read `((cnt, tailLoc), (tailGOff, tailSlab))` for size class `d.c` in cubby `d.fc`. -/
def vbaReadTailInfoGenProg (d : VBACubbyClassInput) :
    Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let e10 ← pure (10 * d.ell)
  if e10 < d.w ∧ d.fc < d.numCubbies ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
    let sPage ← pure (1 <<< (3 * d.ell))
    let offA1 ← pure (d.offAux + d.regWords)
    let clsIdx ← pure (d.fc * (2 * (1 <<< (4 * d.ell))) + 1 + d.c)
    let raw ← readPackedGenProg (((d.base, offA1), (e10, d.w)), clsIdx)
    let cnt ← pure (raw &&& ((1 <<< (6 * d.ell)) - 1))
    let tailLoc ← pure ((raw >>> (6 * d.ell)) &&& ((1 <<< (4 * d.ell)) - 1))
    let slabW ← pure (40 * d.c + 6 * d.ell)
    if 0 < cnt ∧ 0 < sPage / slabW then
      let offA2 ← pure (d.offAux + 2 * d.regWords)
      let ptrBits ← pure (64 * d.b)
      let gIdx ← pure (d.fc * (1 <<< (4 * d.ell)) + tailLoc)
      let tailGOff ← readPackedGenProg (((d.base, offA2), (ptrBits, d.w)), gIdx)
      let bitOff ← pure (((cnt - 1) % (sPage / slabW)) * slabW)
      if tailGOff < d.maxPages ∧ bitOff + slabW ≤ sPage then
        let metaAddr ← pure (d.base + d.offMeta)
        let gPage ← pure (d.instIdx * d.maxPages + tailGOff)
        let tailSlab ← vbaReadSliceGenProg ⟨metaAddr, d.w, sPage, gPage, bitOff, slabW⟩
        pure ((cnt, tailLoc), (tailGOff, tailSlab))
      else pure ((0, 0), (0, 0))
    else pure ((0, 0), (0, 0))
  else pure ((0, 0), (0, 0))

private theorem realizesBounded_vbaReadTailInfoGen :
    RealizesBounded .exact vbaReadTailInfoGenProg vbaCubbyClassWords
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ))) VBACubbyClassPre (fun _ _ => 0) := by
  unfold vbaReadTailInfoGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_vbaReadSliceGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub,
      hr1, hr2, hfitA, hfitM, hfrA, hfrM⟩ := h
    subst hEq
    obtain ⟨hw2, h64e_w, hpg_w, h2pl_w, h6ell_w, hm_lt, hn1, hn2, _⟩ :=
      vbaPool_bounds hell65 h64e h64b hb_pow hiI hmP hcub hfitM
    have h1_4 : 1 ≤ 2 ^ (4 * d.ell) := Nat.one_le_two_pow
    have h1_6 : 1 ≤ 2 ^ (6 * d.ell) := Nat.one_le_two_pow
    have hsh3 : 1 <<< (3 * d.ell) = 2 ^ (3 * d.ell) := Nat.one_shiftLeft _
    have hsh4 : 1 <<< (4 * d.ell) = 2 ^ (4 * d.ell) := Nat.one_shiftLeft _
    have hsh6 : 1 <<< (6 * d.ell) = 2 ^ (6 * d.ell) := Nat.one_shiftLeft _
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    unfold vbaPageBits at hpg_w
    unfold vbaPLocal at h2pl_w hn1 hn2
    have h1_4_w : 2 ^ (4 * d.ell) < 2 ^ d.w := by omega
    have hb_w : d.b < 2 ^ d.w := (by omega : d.b < d.w).trans hw_lt
    have hfit_a1 := vbaFit_a1 hr1 hfitA
    have hfit_a2 := vbaFit_a2 hr2 hfitA
    have hfitA_raw : d.base + d.offAux + 3 * d.regWords < 2 ^ d.w := hfitA
    have hfitM_raw : d.base + d.offMeta +
        (((d.instIdx + 1) * d.maxPages) * 2 ^ (3 * d.ell)) / d.w + 2 < 2 ^ d.w := hfitM
    try unfold Fits)
  all_goals try omega
  all_goals try
    exact (vbaClsIdx_sh_lt hell65 hb_pow (by omega) (by omega)).trans hn1
  all_goals try
    exact (vbaIdx_sh_lt (k := 4 * d.ell) (by omega) _).trans hn2
  all_goals try
    exact (Nat.le_add_right _ _).trans_lt (vbaBitOff_lt hell65 hb_pow h6ell_w
      (vbaMod_div_lt_page (Nat.div_pos (hsh3.symm ▸
        (vbaSlabBits_lt_ell_raw hell65 hb_pow (by omega)).le.trans
          (Nat.pow_le_pow_right Nat.two_pos (by omega))) (by omega))) (by omega))
  all_goals try
    exact vbaBitOff_lt hell65 hb_pow h6ell_w
      (vbaMod_div_lt_page (Nat.div_pos (hsh3.symm ▸
        (vbaSlabBits_lt_ell_raw hell65 hb_pow (by omega)).le.trans
          (Nat.pow_le_pow_right Nat.two_pos (by omega))) (by omega))) (by omega)
  all_goals try refine vbaInstPage_add_lt ?_ hm_lt
  all_goals try omega
  all_goals try exact hfitM.of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  all_goals first
    | exact ⟨d.numCubbies * (2 * 2 ^ (4 * d.ell)), rfl, by omega, by omega,
        vbaClsIdx_sh_lt hell65 hb_pow (by omega) (by omega), hfit_a1⟩
    | exact ⟨d.numCubbies * 2 ^ (4 * d.ell), rfl, by omega, by omega,
        vbaIdx_sh_lt (k := 4 * d.ell) (by omega) _, vbaFit_a2 hr2 hfitA⟩
    | (rw [show 1 <<< (3 * d.ell) = vbaPageBits d.ell from hsh3]
       exact vbaPageSlicePre_of_fitM hw2 (by omega) (by omega)
         (by
           rw [show vbaPageBits d.ell = 1 <<< (3 * d.ell) from hsh3.symm]
           omega)
         hfitM (by
           iterate 6
             try refine frontier_le_step ?_
           exact hfrM))

/-- Unfolding equation for `vbaReadTailInfoGenProg`. -/
theorem vbaReadTailInfoGenProg_eq (d : VBACubbyClassInput) :
    vbaReadTailInfoGenProg d = (do
      let e10 ← pure (10 * d.ell)
      if e10 < d.w ∧ d.fc < d.numCubbies ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
        let sPage ← pure (1 <<< (3 * d.ell))
        let offA1 ← pure (d.offAux + d.regWords)
        let clsIdx ← pure (d.fc * (2 * (1 <<< (4 * d.ell))) + 1 + d.c)
        let raw ← readPackedGenProg (((d.base, offA1), (e10, d.w)), clsIdx)
        let cnt ← pure (raw &&& ((1 <<< (6 * d.ell)) - 1))
        let tailLoc ← pure ((raw >>> (6 * d.ell)) &&& ((1 <<< (4 * d.ell)) - 1))
        let slabW ← pure (40 * d.c + 6 * d.ell)
        if 0 < cnt ∧ 0 < sPage / slabW then
          let offA2 ← pure (d.offAux + 2 * d.regWords)
          let ptrBits ← pure (64 * d.b)
          let gIdx ← pure (d.fc * (1 <<< (4 * d.ell)) + tailLoc)
          let tailGOff ← readPackedGenProg (((d.base, offA2), (ptrBits, d.w)), gIdx)
          let bitOff ← pure (((cnt - 1) % (sPage / slabW)) * slabW)
          if tailGOff < d.maxPages ∧ bitOff + slabW ≤ sPage then
            let metaAddr ← pure (d.base + d.offMeta)
            let gPage ← pure (d.instIdx * d.maxPages + tailGOff)
            let tailSlab ← vbaReadSliceGenProg ⟨metaAddr, d.w, sPage, gPage, bitOff, slabW⟩
            pure ((cnt, tailLoc), (tailGOff, tailSlab))
          else pure ((0, 0), (0, 0))
        else pure ((0, 0), (0, 0))
      else pure ((0, 0), (0, 0))) := by
  rfl

attribute [irreducible] vbaReadTailInfoGenProg

/-- Input record for `vbaSwapAndClearScGenProg`. -/
structure VBASwapClearInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of the `VarBitArray` auxiliary directory regions. -/
  offAux : ℕ
  /-- Words per auxiliary region. -/
  regWords : ℕ
  /-- Word offset of the global `SlotMeta` page pool. -/
  offMeta : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Four-Russians parameter `b`. -/
  b : ℕ
  /-- Sub-chunk entry count `G`. -/
  G : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- `VarBitArray` instance index (`< 4`). -/
  instIdx : ℕ
  /-- Global page budget per `VarBitArray` instance. -/
  maxPages : ℕ
  /-- Global sub-chunk index `sc` being vacated. -/
  sc : ℕ
  /-- Previous `3`-part header word `hOld` at `sc`. -/
  hOld : ℕ
  /-- Raw tail slab bits read from the tail slot of class `c`. -/
  tailSlab : ℕ
deriving Repr, DecidableEq

/-- Explicit `14`-word register encoding of `VBASwapClearInput`. -/
word_enc_structure vbaSwapClearWords : VBASwapClearInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, offMeta : wordWords,
  w : wordWords, b : wordWords, G : wordWords, ell : wordWords,
  numCubbies : wordWords, instIdx : wordWords, maxPages : wordWords, sc : wordWords,
  hOld : wordWords, tailSlab : wordWords

/-- Frontier-bounded safety domain for `vbaSwapAndClearScGenProg`. -/
@[expose] def VBASwapClearPre (w : ℕ) (d : VBASwapClearInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.instIdx < 4 ∧ d.maxPages + 1 < 2 ^ (64 * d.b) ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧
    packedWords (d.numCubbies * (2 ^ (6 * d.ell) / d.G)) (8 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * vbaPLocal d.ell) (64 * d.b) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords) ∧
    Fits w (d.base + d.offMeta +
      (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2) ∧
    d.base + d.offAux + 3 * d.regWords ≤ s.frontier ∧
    d.base + d.offMeta + (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2 ≤
      s.frontier

/-- Swap `d.tailSlab` into `d.sc`'s vacated slab slot (when `d.sc` is non-tail) and clear header
`d.sc` to `0`. -/
def vbaSwapAndClearScGenProg (d : VBASwapClearInput) : Memory.Prog Unit := do
  let e8 ← pure (8 * d.ell)
  if e8 < d.w ∧ 0 < d.G then
    let scPerC ← pure ((1 <<< (6 * d.ell)) / d.G)
    if 0 < scPerC ∧ d.sc < d.numCubbies * scPerC then
      let fc ← pure (d.sc / scPerC)
      let c ← pure (d.hOld &&& ((1 <<< d.ell) - 1))
      if fc < d.numCubbies ∧ 1 ≤ c ∧ c ≤ d.b / 16 + 1 then
        let tailOwnerLoc ← pure (d.tailSlab >>> (40 * c))
        if tailOwnerLoc ≠ d.sc % scPerC ∧ tailOwnerLoc < scPerC then
          let sPage ← pure (1 <<< (3 * d.ell))
          let offA2 ← pure (d.offAux + 2 * d.regWords)
          let ptrBits ← pure (64 * d.b)
          let gIdx ← pure (fc * (1 <<< (4 * d.ell)) +
            ((d.hOld >>> d.ell) &&& ((1 <<< (4 * d.ell)) - 1)))
          let gOff ← readPackedGenProg (((d.base, offA2), (ptrBits, d.w)), gIdx)
          let slabW ← pure (40 * c + 6 * d.ell)
          let bitOff ← pure (((d.hOld >>> (5 * d.ell)) &&& (sPage - 1)) * slabW)
          if gOff < d.maxPages ∧ bitOff + slabW ≤ sPage then
            let metaAddr ← pure (d.base + d.offMeta)
            let gPage ← pure (d.instIdx * d.maxPages + gOff)
            vbaWriteSliceGenProg (⟨metaAddr, d.w, sPage, gPage, bitOff, slabW⟩, d.tailSlab)
            let tailSc ← pure (fc * scPerC + tailOwnerLoc)
            let hMasked ← pure (d.hOld &&& ((1 <<< e8) - 1))
            writePackedGenProg ((((d.base, d.offAux), (e8, d.w)), tailSc), hMasked)
          else pure ()
        else pure ()
      else pure ()
      let z0 ← pure 0
      writePackedGenProg ((((d.base, d.offAux), (e8, d.w)), d.sc), z0)
    else pure ()
  else pure ()

private theorem realizesBounded_vbaSwapAndClearScGen :
    RealizesBounded .exact vbaSwapAndClearScGenProg vbaSwapClearWords
      (WordEncoding.encode (α := Unit)) VBASwapClearPre (fun _ _ => 0) := by
  unfold vbaSwapAndClearScGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_vbaWriteSliceGen,
    realizesBounded_writePackedGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub,
      hr0, hr2, hfitA, hfitM, hfrA, hfrM⟩ := h
    subst hEq
    obtain ⟨hw2, h64e_w, hpg_w, h2pl_w, h6ell_w, hm_lt, _, hn2, _⟩ :=
      vbaPool_bounds hell65 h64e h64b hb_pow hiI hmP hcub hfitM
    have ⟨h1_1, h1_3, h1_4, h1_8⟩ :
        1 ≤ 2 ^ d.ell ∧ 1 ≤ 2 ^ (3 * d.ell) ∧ 1 ≤ 2 ^ (4 * d.ell) ∧ 1 ≤ 2 ^ (8 * d.ell) :=
      ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.one_le_two_pow⟩
    have hsh1 : 1 <<< d.ell = 2 ^ d.ell := Nat.one_shiftLeft _
    have hsh3 : 1 <<< (3 * d.ell) = 2 ^ (3 * d.ell) := Nat.one_shiftLeft _
    have hsh4 : 1 <<< (4 * d.ell) = 2 ^ (4 * d.ell) := Nat.one_shiftLeft _
    have hsh6 : 1 <<< (6 * d.ell) = 2 ^ (6 * d.ell) := Nat.one_shiftLeft _
    have hsh8 : 1 <<< (8 * d.ell) = 2 ^ (8 * d.ell) := Nat.one_shiftLeft _
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have hnSc : d.numCubbies * (2 ^ (6 * d.ell) / d.G) < 2 ^ d.w := vbaNumSc_lt_w hcub
    have hnSc_sh : d.numCubbies * (1 <<< (6 * d.ell) / d.G) < 2 ^ d.w := hsh6.symm ▸ hnSc
    have hb_w : d.b < 2 ^ d.w := (by omega : d.b < d.w).trans hw_lt
    have h1_w : 2 ^ d.ell < 2 ^ d.w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have he8_w : 2 ^ (8 * d.ell) < 2 ^ d.w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hfit_a0 := vbaFit_a0 hr0 hfitA
    have hfitA_raw : d.base + d.offAux + 3 * d.regWords < 2 ^ d.w := hfitA
    unfold vbaPageBits at hpg_w
    unfold vbaPLocal at h2pl_w hn2
    try unfold Fits)
  all_goals try omega
  all_goals try exact (vbaIdx_sh_lt (k := 4 * d.ell) (by omega) _).trans hn2
  all_goals try
    exact (Nat.le_add_right _ _).trans_lt (vbaBitOff_lt hell65 hb_pow h6ell_w
      (vbaAnd_sh_lt (3 * d.ell) _) (by omega))
  all_goals try exact vbaBitOff_lt hell65 hb_pow h6ell_w (vbaAnd_sh_lt (3 * d.ell) _) (by omega)
  all_goals try refine
    (vbaSc_div_add_lt (k := 6 * d.ell) (G := d.G) (numCubbies := d.numCubbies) ?_ ?_).trans hnSc
  all_goals try refine vbaInstPage_add_lt ?_ hm_lt
  all_goals try omega
  all_goals try exact hfitM.of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  all_goals first
    | exact ⟨d.numCubbies * 2 ^ (4 * d.ell), rfl, by omega, by omega,
        vbaIdx_sh_lt (k := 4 * d.ell) (by omega) _, vbaFit_a2 hr2 hfitA⟩
    | (rw [show 1 <<< (3 * d.ell) = vbaPageBits d.ell from hsh3]
       refine vbaPageSlicePre_of_fitM hw2 (by omega) (by omega) ?_ hfitM ?_
       · unfold vbaPageBits
         rw [← hsh3]
         omega
       · iterate 6
           try refine frontier_le_step ?_
         exact hfrM)
    | exact ⟨d.numCubbies * (2 ^ (6 * d.ell) / d.G), rfl, by omega, by omega,
        vbaSc_div_add_lt (by omega) (by omega), hfit_a0⟩
    | exact ⟨d.numCubbies * (2 ^ (6 * d.ell) / d.G), rfl, by omega, by omega,
        hsh6 ▸ (by omega : d.sc < d.numCubbies * (1 <<< (6 * d.ell) / d.G)), hfit_a0⟩

/-- Unfolding equation for `vbaSwapAndClearScGenProg`. -/
theorem vbaSwapAndClearScGenProg_eq (d : VBASwapClearInput) :
    vbaSwapAndClearScGenProg d = (do
      let e8 ← pure (8 * d.ell)
      if e8 < d.w ∧ 0 < d.G then
        let scPerC ← pure ((1 <<< (6 * d.ell)) / d.G)
        if 0 < scPerC ∧ d.sc < d.numCubbies * scPerC then
          let fc ← pure (d.sc / scPerC)
          let c ← pure (d.hOld &&& ((1 <<< d.ell) - 1))
          if fc < d.numCubbies ∧ 1 ≤ c ∧ c ≤ d.b / 16 + 1 then
            let tailOwnerLoc ← pure (d.tailSlab >>> (40 * c))
            if tailOwnerLoc ≠ d.sc % scPerC ∧ tailOwnerLoc < scPerC then
              let sPage ← pure (1 <<< (3 * d.ell))
              let offA2 ← pure (d.offAux + 2 * d.regWords)
              let ptrBits ← pure (64 * d.b)
              let gIdx ← pure (fc * (1 <<< (4 * d.ell)) +
                ((d.hOld >>> d.ell) &&& ((1 <<< (4 * d.ell)) - 1)))
              let gOff ← readPackedGenProg (((d.base, offA2), (ptrBits, d.w)), gIdx)
              let slabW ← pure (40 * c + 6 * d.ell)
              let bitOff ← pure (((d.hOld >>> (5 * d.ell)) &&& (sPage - 1)) * slabW)
              if gOff < d.maxPages ∧ bitOff + slabW ≤ sPage then
                let metaAddr ← pure (d.base + d.offMeta)
                let gPage ← pure (d.instIdx * d.maxPages + gOff)
                vbaWriteSliceGenProg (⟨metaAddr, d.w, sPage, gPage, bitOff, slabW⟩, d.tailSlab)
                let tailSc ← pure (fc * scPerC + tailOwnerLoc)
                let hMasked ← pure (d.hOld &&& ((1 <<< e8) - 1))
                writePackedGenProg ((((d.base, d.offAux), (e8, d.w)), tailSc), hMasked)
              else pure ()
            else pure ()
          else pure ()
          let z0 ← pure 0
          writePackedGenProg ((((d.base, d.offAux), (e8, d.w)), d.sc), z0)
        else pure ()
      else pure ()) := by
  rfl

attribute [irreducible] vbaSwapAndClearScGenProg

/-- Input record for `vbaFinishRemoveClassGenProg`. -/
structure VBAFinishRemoveInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of the `VarBitArray` auxiliary directory regions. -/
  offAux : ℕ
  /-- Words per auxiliary region. -/
  regWords : ℕ
  /-- Word offset of the global `SlotMeta` page pool. -/
  offMeta : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Four-Russians parameter `b`. -/
  b : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- `VarBitArray` instance index (`< 4`). -/
  instIdx : ℕ
  /-- Global page budget per `VarBitArray` instance. -/
  maxPages : ℕ
  /-- Target cubby index `fc`. -/
  fc : ℕ
  /-- Size class `c`. -/
  c : ℕ
  /-- Decremented active slab count `cnt - 1`. -/
  cntNew : ℕ
  /-- Tail local page ID `tailLoc`. -/
  tailLoc : ℕ
  /-- Tail global page offset `tailGOff`. -/
  tailGOff : ℕ
deriving Repr, DecidableEq

/-- Explicit `15`-word register encoding of `VBAFinishRemoveInput`. -/
word_enc_structure vbaFinishRemoveWords : VBAFinishRemoveInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, offMeta : wordWords,
  w : wordWords, b : wordWords, ell : wordWords, numCubbies : wordWords,
  instIdx : wordWords, maxPages : wordWords, fc : wordWords, c : wordWords,
  cntNew : wordWords, tailLoc : wordWords, tailGOff : wordWords

/-- Frontier-bounded safety domain for `vbaFinishRemoveClassGenProg`. -/
@[expose] def VBAFinishRemovePre (w : ℕ) (d : VBAFinishRemoveInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.instIdx < 4 ∧ d.maxPages + 1 < 2 ^ (64 * d.b) ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧ Fits w (d.base + 32) ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords) ∧
    Fits w (d.base + d.offMeta +
      (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2) ∧
    d.base + 32 ≤ s.frontier ∧
    d.base + d.offAux + 3 * d.regWords ≤ s.frontier ∧
    d.base + d.offMeta + (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2 ≤
      s.frontier

/-- Update class `(d.fc, d.c)`'s tail count/page descriptor in `Aux1` and recycle the vacated
tail page if `d.cntNew` divides the per-page slab capacity `sPage / slabW`. -/
def vbaFinishRemoveClassGenProg (d : VBAFinishRemoveInput) : Memory.Prog Unit := do
  let e10 ← pure (10 * d.ell)
  if e10 < d.w ∧ d.fc < d.numCubbies ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
    let sPage ← pure (1 <<< (3 * d.ell))
    let slabW ← pure (40 * d.c + 6 * d.ell)
    if 0 < sPage / slabW ∧ d.cntNew < 1 <<< (6 * d.ell) ∧ d.tailLoc < 1 <<< (4 * d.ell) then
      let cap ← pure (sPage / slabW)
      let offA1 ← pure (d.offAux + d.regWords)
      if d.cntNew % cap = 0 then
        vbaRecycleTailLocalGenProg
          ⟨d.base, offA1, d.ell, d.w, d.numCubbies, d.fc, d.regWords, d.c, d.cntNew, d.tailLoc⟩
        if d.tailGOff < d.maxPages then
          let hdrFreeAddr ← pure (d.base + 16 + 2 * d.instIdx)
          let metaAddr ← pure (d.base + d.offMeta)
          let instPageBase ← pure (d.instIdx * d.maxPages)
          let ptrBits ← pure (64 * d.b)
          vbaFreeGlobalPageGenProg
            ⟨hdrFreeAddr, metaAddr, d.w, sPage, instPageBase, d.maxPages, ptrBits, d.tailGOff⟩
        else pure ()
      else
        let clsIdx ← pure (d.fc * (2 * (1 <<< (4 * d.ell))) + 1 + d.c)
        let newCls ← pure (d.cntNew + (d.tailLoc <<< (6 * d.ell)))
        writePackedGenProg ((((d.base, offA1), (e10, d.w)), clsIdx), newCls)
    else pure ()
  else pure ()

private theorem vbaFinishFreeGlobalPre {w base offMeta instIdx maxPages ell ptrBits tailGOff : ℕ}
    {s : Memory.State} (hw2 : 2 ≤ w) (h64b : ptrBits < w) (hptr_le : ptrBits ≤ 2 ^ (3 * ell))
    (hfHdr : Fits w (base + 16 + 2 * instIdx)) (hfrHdr : base + 16 + 2 * instIdx < s.frontier)
    (him : instIdx * maxPages + maxPages < 2 ^ w)
    (hfitM : Fits w (base + offMeta + (((instIdx + 1) * maxPages) * 2 ^ (3 * ell)) / w + 2))
    (hfrM : base + offMeta + (((instIdx + 1) * maxPages) * 2 ^ (3 * ell)) / w + 2 ≤ s.frontier) :
    VBAFreeGlobalPre w ⟨base + 16 + 2 * instIdx, base + offMeta, w, 1 <<< (3 * ell),
      instIdx * maxPages, maxPages, ptrBits, tailGOff⟩ s := by
  have hsh3 : 1 <<< (3 * ell) = 2 ^ (3 * ell) := Nat.one_shiftLeft _
  refine ⟨rfl, hw2, h64b, hsh3.symm ▸ hptr_le, hfHdr, hfrHdr, him, fun g hg => ?_⟩
  dsimp only
  rw [hsh3]
  have hdiv : pageSliceWordOff w (2 ^ (3 * ell)) (instIdx * maxPages + g) 0 ≤
      ((instIdx + 1) * maxPages * 2 ^ (3 * ell)) / w := by
    rw [pageSliceWordOff_eq_div (by omega), show 2 ^ (3 * ell) = vbaPageBits ell from rfl]
    exact vbaPage_div_le g 0 hg (Nat.zero_le _)
  exact ⟨hfitM.of_le (by omega), by omega⟩

private theorem realizesBounded_vbaFinishRemoveClassGen :
    RealizesBounded .exact vbaFinishRemoveClassGenProg vbaFinishRemoveWords
      (WordEncoding.encode (α := Unit)) VBAFinishRemovePre (fun _ _ => 0) := by
  unfold vbaFinishRemoveClassGenProg
  realize [realizesBounded_writePackedGen, realizesBounded_vbaRecycleTailLocalGen,
    realizesBounded_vbaFreeGlobalPageGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hf32,
      hr1, hfitA, hfitM, hfr32, hfrA, hfrM⟩ := h
    subst hEq
    obtain ⟨hw2, h64e_w, hpg_w, h2pl_w, h6ell_w, hm_lt, hn1, _, h10w⟩ :=
      vbaPool_bounds hell65 h64e h64b hb_pow hiI hmP hcub hfitM
    have h1_6 : 1 ≤ 2 ^ (6 * d.ell) := Nat.one_le_two_pow
    have hsh3 : 1 <<< (3 * d.ell) = 2 ^ (3 * d.ell) := Nat.one_shiftLeft _
    have hsh4 : 1 <<< (4 * d.ell) = 2 ^ (4 * d.ell) := Nat.one_shiftLeft _
    have hsh6 : 1 <<< (6 * d.ell) = 2 ^ (6 * d.ell) := Nat.one_shiftLeft _
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    unfold vbaPageBits at hpg_w
    unfold vbaPLocal at h2pl_w hn1
    have h1_4_w : 2 ^ (4 * d.ell) < 2 ^ d.w := by omega
    have h6_10 : 2 ^ (6 * d.ell) ≤ 2 ^ (10 * d.ell) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    have him : d.instIdx * d.maxPages + d.maxPages < 2 ^ d.w :=
      (Nat.succ_mul d.instIdx d.maxPages) ▸ hm_lt
    have hfit_a1 := vbaFit_a1 hr1 hfitA
    have hf32_raw : d.base + 32 < 2 ^ d.w := hf32
    have hfitA_raw : d.base + d.offAux + 3 * d.regWords < 2 ^ d.w := hfitA
    unfold vbaPageBits at hfitM hfrM
    try unfold Fits)
  all_goals try omega
  all_goals try exact (vbaClsIdx_sh_lt hell65 hb_pow (by omega) (by omega)).trans hn1
  all_goals try exact hfitM.of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  all_goals try
    exact ((Nat.add_lt_add (by omega : d.cntNew < 2 ^ (6 * d.ell))
      (vbaCore_shl_lt (x := d.tailLoc) (a := 4 * d.ell) (sh := 6 * d.ell) (b := 10 * d.ell)
        (by omega) (by omega))).trans_le
      (by omega : 2 ^ (6 * d.ell) + 2 ^ (10 * d.ell) ≤ 2 * 2 ^ (10 * d.ell))).trans_le h10w
  all_goals first
    | (dsimp only [VBARecycleTailPre]
       refine ⟨rfl, hell65, h64e_w, hcub, hr1, hfitA.of_le (by omega), ?_⟩
       unfold vbaPLocal at hr1 ⊢
       omega)
    | exact vbaFinishFreeGlobalPre hw2 h64b
        ((by omega : 64 * d.b ≤ 2 ^ d.ell).trans
          (Nat.pow_le_pow_right Nat.two_pos (by omega : d.ell ≤ 3 * d.ell)))
        (hf32.of_le (by omega))
        (frontier_lt_step (lt_of_lt_of_le (by omega : d.base + 16 + 2 * d.instIdx < d.base + 32)
          hfr32))
        him hfitM (frontier_le_step hfrM)
    | exact ⟨d.numCubbies * (2 * 2 ^ (4 * d.ell)), rfl, by omega, by omega,
        vbaClsIdx_sh_lt hell65 hb_pow (by omega) (by omega), hfit_a1⟩

/-- Unfolding equation for `vbaFinishRemoveClassGenProg`. -/
theorem vbaFinishRemoveClassGenProg_eq (d : VBAFinishRemoveInput) :
    vbaFinishRemoveClassGenProg d = (do
      let e10 ← pure (10 * d.ell)
      if e10 < d.w ∧ d.fc < d.numCubbies ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
        let sPage ← pure (1 <<< (3 * d.ell))
        let slabW ← pure (40 * d.c + 6 * d.ell)
        if 0 < sPage / slabW ∧ d.cntNew < 1 <<< (6 * d.ell) ∧
            d.tailLoc < 1 <<< (4 * d.ell) then
          let cap ← pure (sPage / slabW)
          let offA1 ← pure (d.offAux + d.regWords)
          if d.cntNew % cap = 0 then
            vbaRecycleTailLocalGenProg
              ⟨d.base, offA1, d.ell, d.w, d.numCubbies, d.fc, d.regWords, d.c, d.cntNew,
                d.tailLoc⟩
            if d.tailGOff < d.maxPages then
              let hdrFreeAddr ← pure (d.base + 16 + 2 * d.instIdx)
              let metaAddr ← pure (d.base + d.offMeta)
              let instPageBase ← pure (d.instIdx * d.maxPages)
              let ptrBits ← pure (64 * d.b)
              vbaFreeGlobalPageGenProg
                ⟨hdrFreeAddr, metaAddr, d.w, sPage, instPageBase, d.maxPages, ptrBits, d.tailGOff⟩
            else pure ()
          else
            let clsIdx ← pure (d.fc * (2 * (1 <<< (4 * d.ell))) + 1 + d.c)
            let newCls ← pure (d.cntNew + (d.tailLoc <<< (6 * d.ell)))
            writePackedGenProg ((((d.base, offA1), (e10, d.w)), clsIdx), newCls)
        else pure ()
      else pure ()) := by
  rfl

attribute [irreducible] vbaFinishRemoveClassGenProg

/-- Input record for `vbaRemoveCoreGenProg`. -/
structure VBARemoveInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of the `VarBitArray` auxiliary directory regions. -/
  offAux : ℕ
  /-- Words per auxiliary region. -/
  regWords : ℕ
  /-- Word offset of the global `SlotMeta` page pool. -/
  offMeta : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Four-Russians parameter `b`. -/
  b : ℕ
  /-- Sub-chunk entry count `G`. -/
  G : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- `VarBitArray` instance index (`< 4`). -/
  instIdx : ℕ
  /-- Global page budget per `VarBitArray` instance. -/
  maxPages : ℕ
  /-- Global sub-chunk index `sc` to remove from its current size class. -/
  sc : ℕ
deriving Repr, DecidableEq

/-- Explicit `12`-word register encoding of `VBARemoveInput`. -/
word_enc_structure vbaRemoveWords : VBARemoveInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, offMeta : wordWords,
  w : wordWords, b : wordWords, G : wordWords, ell : wordWords,
  numCubbies : wordWords, instIdx : wordWords, maxPages : wordWords, sc : wordWords

/-- Frontier-bounded safety domain for `vbaRemoveCoreGenProg`. -/
@[expose] def VBARemovePre (w : ℕ) (d : VBARemoveInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.instIdx < 4 ∧ d.maxPages + 1 < 2 ^ (64 * d.b) ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧ Fits w (d.base + 32) ∧
    packedWords (d.numCubbies * (2 ^ (6 * d.ell) / d.G)) (8 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * vbaPLocal d.ell) (64 * d.b) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords) ∧
    Fits w (d.base + d.offMeta +
      (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2) ∧
    d.base + 32 ≤ s.frontier ∧
    d.base + d.offAux + 3 * d.regWords ≤ s.frontier ∧
    d.base + d.offMeta + (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2 ≤
      s.frontier

/-- Swap-compact removal of sub-chunk `d.sc` from its current `VarBitArray` size class (`O(1)`). -/
def vbaRemoveCoreGenProg (d : VBARemoveInput) : Memory.Prog Unit := do
  let e8 ← pure (8 * d.ell)
  if 10 * d.ell < d.w ∧ 0 < d.G then
    let scPerC ← pure ((1 <<< (6 * d.ell)) / d.G)
    if 0 < scPerC ∧ d.sc < d.numCubbies * scPerC then
      let hOld ← readPackedGenProg (((d.base, d.offAux), (e8, d.w)), d.sc)
      let c ← pure (hOld &&& ((1 <<< d.ell) - 1))
      if c = 0 then
        pure ()
      else if c ≤ d.b / 16 + 1 then
        let fc ← pure (d.sc / scPerC)
        if fc < d.numCubbies ∧ 0 < (1 <<< (3 * d.ell)) / (40 * c + 6 * d.ell) then
          let info ← vbaReadTailInfoGenProg
            ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.ell,
              d.numCubbies, d.instIdx, d.maxPages, fc, c⟩
          let ((cnt, tailLoc), (tailGOff, tailSlab)) := info
          if 0 < cnt ∧ cnt ≤ (1 <<< (6 * d.ell)) ∧ tailLoc < (1 <<< (4 * d.ell)) then
            vbaSwapAndClearScGenProg
              ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.G, d.ell,
                d.numCubbies, d.instIdx, d.maxPages, d.sc, hOld, tailSlab⟩
            let cntNew ← pure (cnt - 1)
            vbaFinishRemoveClassGenProg
              ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.ell,
                d.numCubbies, d.instIdx, d.maxPages, fc, c, cntNew, tailLoc, tailGOff⟩
          else pure ()
        else pure ()
      else pure ()
    else pure ()
  else pure ()

/-- Uniform width-free `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`vbaRemoveCoreGenProg`. -/
theorem realizesBounded_vbaRemoveCoreGen :
    RealizesBounded .exact vbaRemoveCoreGenProg vbaRemoveWords (WordEncoding.encode (α := Unit))
      VBARemovePre (fun _ _ => 0) := by
  unfold vbaRemoveCoreGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_vbaReadTailInfoGen,
    realizesBounded_vbaSwapAndClearScGen, realizesBounded_vbaFinishRemoveClassGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hf32,
      hr0, hr1, hr2, hfitA, hfitM, hfr32, hfrA, hfrM⟩ := h
    subst hEq
    obtain ⟨hw2, h64e_w, hpg_w, h2pl_w, h6ell_w, hm_lt, _, _, _⟩ :=
      vbaPool_bounds hell65 h64e h64b hb_pow hiI hmP hcub hfitM
    have hnSc : d.numCubbies * (2 ^ (6 * d.ell) / d.G) < 2 ^ d.w := vbaNumSc_lt_w hcub
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have hb_w : d.b < 2 ^ d.w := (by omega : d.b < d.w).trans hw_lt
    have h1_1 : 1 ≤ 2 ^ d.ell := Nat.one_le_two_pow
    have h1_3 : 1 ≤ 2 ^ (3 * d.ell) := Nat.one_le_two_pow
    have h1_4 : 1 ≤ 2 ^ (4 * d.ell) := Nat.one_le_two_pow
    have h1_6 : 1 ≤ 2 ^ (6 * d.ell) := Nat.one_le_two_pow
    have hsh1 : 1 <<< d.ell = 2 ^ d.ell := Nat.one_shiftLeft _
    have hsh3 : 1 <<< (3 * d.ell) = 2 ^ (3 * d.ell) := Nat.one_shiftLeft _
    have hsh4 : 1 <<< (4 * d.ell) = 2 ^ (4 * d.ell) := Nat.one_shiftLeft _
    have hsh6 : 1 <<< (6 * d.ell) = 2 ^ (6 * d.ell) := Nat.one_shiftLeft _
    have hnSc_sh : d.numCubbies * (1 <<< (6 * d.ell) / d.G) < 2 ^ d.w := hsh6.symm ▸ hnSc
    have h3_w : 2 ^ (3 * d.ell) < 2 ^ d.w := by
      unfold vbaPageBits at hpg_w
      exact hpg_w
    have h1_w : 2 ^ d.ell < 2 ^ d.w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hfit_a0 := vbaFit_a0 hr0 hfitA
    have hfitA_raw : d.base + d.offAux + 3 * d.regWords < 2 ^ d.w := hfitA
    have hfitM_raw : d.base + d.offMeta +
        (((d.instIdx + 1) * d.maxPages) * 2 ^ (3 * d.ell)) / d.w + 2 < 2 ^ d.w := hfitM
    unfold vbaPLocal vbaPageBits at *
    try unfold Fits)
  all_goals try omega
  all_goals try
    refine ⟨rfl, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hr1, hr2, hfitA, hfitM, ?_, ?_⟩
  all_goals try
    refine ⟨rfl, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hr0, hr2, hfitA, hfitM, ?_, ?_⟩
  all_goals try
    refine ⟨rfl, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hf32, hr1, hfitA, hfitM,
      ?_, ?_, ?_⟩
  all_goals try
    exact ⟨d.numCubbies * (2 ^ (6 * d.ell) / d.G), rfl, by omega, by omega,
      hsh6 ▸ (by omega : d.sc < d.numCubbies * (1 <<< (6 * d.ell) / d.G)), hfit_a0⟩
  all_goals
    iterate 6
      try refine frontier_le_step ?_
    first | exact hfr32 | exact hfrA | exact hfrM

/-- Unfolding equation for `vbaRemoveCoreGenProg`. -/
theorem vbaRemoveCoreGenProg_eq (d : VBARemoveInput) :
    vbaRemoveCoreGenProg d = (do
      let e8 ← pure (8 * d.ell)
      if 10 * d.ell < d.w ∧ 0 < d.G then
        let scPerC ← pure ((1 <<< (6 * d.ell)) / d.G)
        if 0 < scPerC ∧ d.sc < d.numCubbies * scPerC then
          let hOld ← readPackedGenProg (((d.base, d.offAux), (e8, d.w)), d.sc)
          let c ← pure (hOld &&& ((1 <<< d.ell) - 1))
          if c = 0 then
            pure ()
          else if c ≤ d.b / 16 + 1 then
            let fc ← pure (d.sc / scPerC)
            if fc < d.numCubbies ∧ 0 < (1 <<< (3 * d.ell)) / (40 * c + 6 * d.ell) then
              let info ← vbaReadTailInfoGenProg
                ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.ell,
                  d.numCubbies, d.instIdx, d.maxPages, fc, c⟩
              let ((cnt, tailLoc), (tailGOff, tailSlab)) := info
              if 0 < cnt ∧ cnt ≤ (1 <<< (6 * d.ell)) ∧ tailLoc < (1 <<< (4 * d.ell)) then
                vbaSwapAndClearScGenProg
                  ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.G, d.ell,
                    d.numCubbies, d.instIdx, d.maxPages, d.sc, hOld, tailSlab⟩
                let cntNew ← pure (cnt - 1)
                vbaFinishRemoveClassGenProg
                  ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.ell,
                    d.numCubbies, d.instIdx, d.maxPages, fc, c, cntNew, tailLoc, tailGOff⟩
              else pure ()
            else pure ()
          else pure ()
        else pure ()
      else pure ()) := by
  rfl

attribute [irreducible] vbaRemoveCoreGenProg

/-! ## Section 4: Non-Vacuous Concrete Witness -/

private theorem vbaRem_packed_le {N k w a c m : ℕ} (hw : 2 ≤ w) (hN : N ≤ 2 ^ a)
    (hk : k ≤ 2 ^ c) (hac : 1 ≤ a + c) (hle : a + c + 1 ≤ m) :
    packedWords N k w ≤ 2 ^ m := by
  have hpw : packedWords N k w ≤ N * k + 2 := by
    unfold packedWords
    by_cases h0 : N * k = 0
    · rw [h0, Nat.zero_add, Nat.div_eq_of_lt (by omega : w - 1 < w)]
    · have hmul : 1 * (w - 1) ≤ (N * k) * (w - 1) :=
        Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero h0)
      rw [Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm (N * k) w] at hmul
      have hdiv : (N * k + w - 1) / w ≤ N * k := Nat.div_le_of_le_mul (by omega)
      omega
  have h1 : N * k ≤ 2 ^ (a + c) := (Nat.mul_le_mul hN hk).trans_eq (Nat.pow_add 2 a c).symm
  have h2 : 2 ≤ 2 ^ (a + c) := (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos hac)
  have hpow : 2 * 2 ^ (a + c) ≤ 2 ^ m :=
    (Nat.pow_succ' (n := a + c)).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos hle)
  omega

private theorem vbaRem_witness {b rExp regW ell w : ℕ} (hb : b = 4162) (hrExp : rExp = 402)
    (hreg : regW = 2 ^ rExp) (hell : ell = 65) (hw : w = 266369) :
    ∃ (d : VBARemoveInput) (s : Memory.State),
      VBARemovePre w d s ∧ Memory.WellFormed w s := by
  let offM := 32 + 3 * regW
  let fr := offM + vbaPageBits ell / w + 2
  have hdiv : vbaPageBits ell / w ≤ 2 ^ (3 * ell) := by
    unfold vbaPageBits
    exact Nat.div_le_self _ _
  have h195 : 2 ^ (3 * ell) ≤ regW :=
    hreg ▸ Nat.pow_le_pow_right Nat.two_pos (by omega)
  have h8mul : 8 * regW ≤ 2 ^ w := by
    rw [hreg, show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hreg_ge : 64 ≤ regW :=
    hreg ▸ (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hfit_m : Fits w fr := by
    unfold Fits
    dsimp only [fr, offM]
    omega
  have hfr_eq :
      0 + offM + (((0 + 1) * 1) * vbaPageBits ell) / w + 2 = fr := by
    simp only [fr, Nat.zero_add, Nat.one_mul]
  have hpre : VBARemovePre w ⟨0, 32, regW, offM, w, b, 2, ell, 1, 0, 1, 0⟩ ⟨fun _ => 0, fr⟩ := by
    dsimp only [VBARemovePre]
    refine ⟨rfl, by omega, by omega, by omega, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hfr_eq ▸ hfit_m, ?_, ?_, hfr_eq.le⟩
    · exact (Nat.le_div_iff_mul_le (by decide)).mpr (((by omega : b * 64 ≤ 524288).trans
        (by decide : 524288 ≤ 2 ^ 19)).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    · have : 2 < 2 ^ (64 * b) := (by decide : 2 < 2 ^ 2).trans_le
        (Nat.pow_le_pow_right Nat.two_pos (by omega))
      omega
    · rw [show (1 + 1 : ℕ) = 2 by decide]
      exact (Nat.pow_succ' (n := 6 * ell)).symm.le.trans_lt
        (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    · unfold Fits
      rw [Nat.zero_add]
      exact (by decide : 32 < 2 ^ 6).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
    · rw [Nat.one_mul, hreg]
      exact vbaRem_packed_le (a := 6 * ell) (c := 10) (m := rExp) (by omega)
        (Nat.div_le_self _ _) ((by omega : 8 * ell ≤ 1024).trans (by decide)) (by omega) (by omega)
    · rw [Nat.one_mul, hreg]
      refine vbaRem_packed_le (a := 4 * ell + 1) (c := 10) (m := rExp) (by omega) ?_
        ((by omega : 10 * ell ≤ 1024).trans (by decide)) (by omega) (by omega)
      unfold vbaPLocal
      exact (Nat.pow_succ' (n := 4 * ell)).symm.le
    · rw [Nat.one_mul, hreg]
      refine vbaRem_packed_le (a := 4 * ell) (c := 19) (m := rExp) (by omega) ?_
        ((by omega : 64 * b ≤ 524288).trans (by decide)) (by omega) (by omega)
      unfold vbaPLocal
      exact le_rfl
    · unfold Fits
      rw [Nat.zero_add]
      omega
    · exact (by omega : 0 + 32 ≤ 32 + 3 * regW).trans
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 2))
    · exact (by omega : 0 + 32 + 3 * regW ≤ 32 + 3 * regW).trans
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 2))
  exact ⟨_, _, hpre, ⟨by omega, fun _ => Nat.two_pow_pos _⟩⟩

private example : ∃ (d : VBARemoveInput) (s : Memory.State),
    VBARemovePre 266369 d s ∧ Memory.WellFormed 266369 s ∧
    RealizesBounded .exact vbaRemoveCoreGenProg vbaRemoveWords (WordEncoding.encode (α := Unit))
      VBARemovePre (fun _ _ => 0) :=
  let ⟨d, s, hpre, hwf⟩ := vbaRem_witness rfl rfl rfl rfl rfl
  ⟨d, s, hpre, hwf, realizesBounded_vbaRemoveCoreGen⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
end
