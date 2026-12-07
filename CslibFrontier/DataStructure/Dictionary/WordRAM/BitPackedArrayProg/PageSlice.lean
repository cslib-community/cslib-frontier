/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Accessors
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Overflow-Free Paged Bit-Slice Accessors over `readBitSliceGenProg` / `writeBitSliceGenProg`

This module provides overflow-free Word-RAM bit-slice addressing (`PageSliceAddr`,
`pageSliceWordOff`, `pageSliceBitOff`, `pageSliceAddrProg`) for paged bit arenas whose total bit
capacity `pageIdx * pageBits + bitInPage` may exceed `2 ^ w` while total word capacity fits in
`w` bits, delegating reads and writes directly to `ResizableSuccinct.readBitSliceGenProg` and
`ResizableSuccinct.writeBitSliceGenProg`.

## Main definitions

* `PageSliceAddr`, `pageSliceAddrWords`: 5-word page-slice descriptor.
* `pageSliceWordOff`, `pageSliceBitOff`, `pageSliceAddrProg`: overflow-free `(wOff, bOff)`
  computation for `(pageIdx, pageBits, bitInPage)`.
* `readPageSliceGenProg`, `writePageSliceGenProg`: parameter-free `Memory.Prog` operations.

## Main results

* `pageSliceWordOff_eq_div`, `pageSliceBitOff_eq_mod`: exactness of overflow-free addressing.
* `realizesBounded_pageSliceAddr`, `realizesBounded_readPageSliceGen`,
  `realizesBounded_writePageSliceGen`: `RealizesBounded .exact` certificates.
* `framedTriple_readPageSliceGen`, `framedTriple_writePageSliceGen`: `Memory.FramedTriple`
  specifications.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: Overflow-free paged bit-slice addressing -/

/-- Five-word descriptor for reading or writing a `width`-bit (`≤ w`) slice inside a paged bit
arena at word offset `pageWordOff` plus bit offset `bitInPage`. -/
structure PageSliceAddr where
  /-- Base word address of the bit arena. -/
  base : ℕ
  /-- Pre-scaled word offset from `base`. -/
  pageWordOff : ℕ
  /-- Bit offset relative to `base + pageWordOff`. -/
  bitInPage : ℕ
  /-- Slice width in bits (`≤ w`). -/
  width : ℕ
  /-- Machine word width in bits (`0 < w`). -/
  w : ℕ
  deriving DecidableEq, Repr

/-- Explicit 5-word encoding of `PageSliceAddr`. -/
word_enc_structure pageSliceAddrWords : PageSliceAddr where
  base : wordWords,
  pageWordOff : wordWords,
  bitInPage : wordWords,
  width : wordWords,
  w : wordWords

/-- Combined word offset `a.pageWordOff + a.bitInPage / a.w` relative to `a.base`. -/
@[expose, wram_arith] def PageSliceAddr.wordOff (a : PageSliceAddr) : ℕ :=
  a.pageWordOff + a.bitInPage / a.w

/-- Bit offset `a.bitInPage % a.w` within word `a.base + a.wordOff`. -/
@[expose, wram_arith] def PageSliceAddr.bitOff (a : PageSliceAddr) : ℕ :=
  a.bitInPage % a.w

/-- Number of consecutive words touched by `PageSliceAddr` (`2`). -/
@[expose, wram_arith] def PageSliceAddr.touchedWords (_ : PageSliceAddr) : ℕ := 2

/-- Validity predicate for `PageSliceAddr` against memory state `s`. -/
structure PageSliceAddr.Valid (a : PageSliceAddr) (s : Memory.State) : Prop where
  /-- Word width is positive. -/
  w_pos : 0 < a.w
  /-- Slice width fits in one word. -/
  width_le : a.width ≤ a.w
  /-- Both accessed words lie strictly below `s.frontier`. -/
  in_bounds : a.base + a.wordOff + 1 < s.frontier

/-- Overflow-free word offset equal to `(pageIdx * pageBits + bitInPage) / w`. -/
@[expose, wram_arith] def pageSliceWordOff (w pageBits pageIdx bitInPage : ℕ) : ℕ :=
  let prodR := (pageIdx % w) * (pageBits % w)
  let sumMod := prodR % w + bitInPage % w
  (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) + prodR / w +
    bitInPage / w + sumMod / w

/-- Overflow-free bit offset equal to `(pageIdx * pageBits + bitInPage) % w`. -/
@[expose, wram_arith] def pageSliceBitOff (w pageBits pageIdx bitInPage : ℕ) : ℕ :=
  (((pageIdx % w) * (pageBits % w)) % w + bitInPage % w) % w

private theorem pageIdx_mul_pageBits_decomp (w pageBits pageIdx : ℕ) :
    pageIdx * pageBits =
      ((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
        ((pageIdx % w) * (pageBits % w)) / w) * w +
      ((pageIdx % w) * (pageBits % w)) % w := by
  have h1 : pageIdx = (pageIdx / w) * w + pageIdx % w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h2 : pageBits = (pageBits / w) * w + pageBits % w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h3 : (pageIdx % w) * (pageBits % w) =
      (((pageIdx % w) * (pageBits % w)) / w) * w + ((pageIdx % w) * (pageBits % w)) % w := by
    rw [Nat.mul_comm _ w, Nat.div_add_mod]
  calc pageIdx * pageBits
      = ((pageIdx / w) * w + pageIdx % w) * pageBits := by rw [← h1]
    _ = (pageIdx / w) * pageBits * w + (pageIdx % w) * ((pageBits / w) * w + pageBits % w) := by
        conv_lhs => rw [Nat.add_mul]
        conv_lhs =>
          arg 2
          rw [h2]
        ring
    _ = (pageIdx / w) * pageBits * w + (pageIdx % w) * (pageBits / w) * w +
        ((pageIdx % w) * (pageBits % w)) := by ring
    _ = ((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w)) * w +
        ((((pageIdx % w) * (pageBits % w)) / w) * w +
          ((pageIdx % w) * (pageBits % w)) % w) := by
        rw [← h3]
        ring
    _ = _ := by ring

/-- Exact global bit identity `pageSliceWordOff * w + pageSliceBitOff =
pageIdx * pageBits + bitInPage`. -/
theorem pageSliceWordOff_mul_add_bitOff (w pageBits pageIdx bitInPage : ℕ) :
    pageSliceWordOff w pageBits pageIdx bitInPage * w +
      pageSliceBitOff w pageBits pageIdx bitInPage =
    pageIdx * pageBits + bitInPage := by
  unfold pageSliceWordOff pageSliceBitOff
  set prodR := (pageIdx % w) * (pageBits % w)
  set sumMod := prodR % w + bitInPage % w
  have hb : bitInPage = (bitInPage / w) * w + bitInPage % w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hs : sumMod = (sumMod / w) * w + sumMod % w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hp := pageIdx_mul_pageBits_decomp w pageBits pageIdx
  calc ((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) + prodR / w +
        bitInPage / w + sumMod / w) * w + sumMod % w
      = (((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) + prodR / w) * w) +
          (bitInPage / w) * w + ((sumMod / w) * w + sumMod % w) := by ring
    _ = (((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) + prodR / w) * w +
          prodR % w) + ((bitInPage / w) * w + bitInPage % w) := by
        rw [← hs]
        dsimp only [sumMod]
        ring
    _ = pageIdx * pageBits + bitInPage := by rw [← hp, ← hb]

/-- `pageSliceWordOff` equals `(pageIdx * pageBits + bitInPage) / w`. -/
theorem pageSliceWordOff_eq_div {w : ℕ} (hw : 0 < w)
    (pageBits pageIdx bitInPage : ℕ) :
    pageSliceWordOff w pageBits pageIdx bitInPage = (pageIdx * pageBits + bitInPage) / w := by
  have hmul := pageSliceWordOff_mul_add_bitOff w pageBits pageIdx bitInPage
  have hlt : pageSliceBitOff w pageBits pageIdx bitInPage < w := Nat.mod_lt _ hw
  rw [← hmul, Nat.mul_comm _ w, Nat.mul_add_div hw, Nat.div_eq_of_lt hlt, Nat.add_zero]

/-- `pageSliceBitOff` equals `(pageIdx * pageBits + bitInPage) % w`. -/
theorem pageSliceBitOff_eq_mod {w : ℕ} (hw : 0 < w)
    (pageBits pageIdx bitInPage : ℕ) :
    pageSliceBitOff w pageBits pageIdx bitInPage = (pageIdx * pageBits + bitInPage) % w := by
  have hmul := pageSliceWordOff_mul_add_bitOff w pageBits pageIdx bitInPage
  have hlt : pageSliceBitOff w pageBits pageIdx bitInPage < w := Nat.mod_lt _ hw
  rw [← hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Overflow-free Word-RAM program computing `PageSliceAddr` from
`((base, (pageBits, pageIdx)), (bitInPage, (width, w)))`. -/
@[expose] def pageSliceAddrProg : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) → Memory.Prog PageSliceAddr
  | ((base, (pageBits, pageIdx)), (bitInPage, (width, w))) => do
    let qp ← pure (pageBits / w)
    let rp ← pure (pageBits % w)
    let qid ← pure (pageIdx / w)
    let rid ← pure (pageIdx % w)
    let prodR ← pure (rid * rp)
    let qb ← pure (bitInPage / w)
    let rb ← pure (bitInPage % w)
    let sumMod ← pure (prodR % w + rb)
    let wOff ← pure (qid * pageBits + rid * qp + prodR / w + qb + sumMod / w)
    let bOff ← pure (sumMod % w)
    pure ⟨base, wOff, bOff, width, w⟩

/-- Precondition for `pageSliceAddrProg`: `2 ≤ w` and the resulting word offset fits in `w`. -/
@[expose] def PageSliceCoordPre (w : ℕ) :
    (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | ((_, (pageBits, pageIdx)), (bitInPage, (_, wVal))), _ =>
    w = wVal ∧ 2 ≤ w ∧ Fits w (pageSliceWordOff w pageBits pageIdx bitInPage)

/-- `pageSliceAddrProg` leaves memory unchanged at zero memory cost. -/
theorem clientState_pageSliceAddrProg (d : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageSliceAddrProg d) = s := by
  rcases d with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rfl

/-- `pageSliceAddrProg` returns the pure `PageSliceAddr` with `pageSliceWordOff` and
`pageSliceBitOff`. -/
@[simp] theorem clientResult_pageSliceAddrProg (base pageBits pageIdx bitInPage width w : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (pageSliceAddrProg ((base, (pageBits, pageIdx)), (bitInPage, (width, w)))) =
      ⟨base, pageSliceWordOff w pageBits pageIdx bitInPage,
        pageSliceBitOff w pageBits pageIdx bitInPage, width, w⟩ := rfl

private theorem pageSliceCoord_arith {w : ℕ} (hw2 : 2 ≤ w) {pageBits pageIdx bitInPage : ℕ}
    (hfit : Fits w (pageSliceWordOff w pageBits pageIdx bitInPage)) :
    (pageIdx % w) * (pageBits % w) < 2 ^ w ∧
      ((pageIdx % w) * (pageBits % w)) % w + bitInPage % w < 2 ^ w ∧
      (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
        ((pageIdx % w) * (pageBits % w)) / w + bitInPage / w < 2 ^ w ∧
      (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
        ((pageIdx % w) * (pageBits % w)) / w < 2 ^ w ∧
      (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) < 2 ^ w := by
  have hw : 0 < w := by omega
  have h1 : (pageIdx % w) * (pageBits % w) < 2 ^ w :=
    mod_mul_lt_two_pow hw (Nat.mod_lt _ hw).le pageIdx
  have h2w : 2 * w ≤ 2 ^ w := Nat.mul_le_pow (a := 2) (by decide) w
  have h2 : ((pageIdx % w) * (pageBits % w)) % w + bitInPage % w < 2 ^ w := by
    have := Nat.mod_lt ((pageIdx % w) * (pageBits % w)) hw
    have := Nat.mod_lt bitInPage hw
    omega
  have hwo : pageSliceWordOff w pageBits pageIdx bitInPage < 2 ^ w := hfit
  unfold pageSliceWordOff at hwo
  dsimp only at hwo
  have hlt3 : (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
      ((pageIdx % w) * (pageBits % w)) / w + bitInPage / w < 2 ^ w :=
    (Nat.le_add_right _ _).trans_lt hwo
  have hlt4 : (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
      ((pageIdx % w) * (pageBits % w)) / w < 2 ^ w :=
    (Nat.le_add_right _ _).trans_lt hlt3
  have hlt5 : (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) < 2 ^ w :=
    (Nat.le_add_right _ _).trans_lt hlt4
  exact ⟨h1, h2, hlt3, hlt4, hlt5⟩

/-- Frontier-bounded `RealizesBounded .exact` certificate for `pageSliceAddrProg`. -/
theorem realizesBounded_pageSliceAddr :
    RealizesBounded .exact pageSliceAddrProg
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)))) pageSliceAddrWords
      PageSliceCoordPre (fun _ _ => 0) := by
  realize
  all_goals (
    rcases d with ⟨⟨base, ⟨pageBits, pageIdx⟩⟩, ⟨bitInPage, ⟨width, wVal⟩⟩⟩
    obtain ⟨hwEq, hw2, hfit⟩ := h
    subst hwEq
    have har := pageSliceCoord_arith hw2 hfit
    have hw0 : w ≠ 0 := by omega
    have hwo : pageSliceWordOff w pageBits pageIdx bitInPage < 2 ^ w := hfit
    unfold pageSliceWordOff at hwo
    dsimp only at hwo
    try unfold Fits)
  all_goals first
    | exact hw0
    | exact har.1
    | exact har.2.1
    | omega

/-! ## Section 2: `readPageSliceGenProg` and `writePageSliceGenProg` -/

/-- Parameter-free `Memory.Prog` reading a `a.width`-bit (`≤ a.w`) slice at `PageSliceAddr`. -/
@[expose] def readPageSliceGenProg (a : PageSliceAddr) : Memory.Prog ℕ := do
  let wOff ← pure (a.pageWordOff + a.bitInPage / a.w)
  let bOff ← pure (a.bitInPage % a.w)
  readBitSliceGenProg ((a.base, (wOff, bOff)), (a.width, a.w))

/-- Parameter-free `Memory.Prog` writing `val` into `a.width`-bit slice at `a : PageSliceAddr`. -/
@[expose] def writePageSliceGenProg : PageSliceAddr × ℕ → Memory.Prog Unit
  | (a, val) => do
    let wOff ← pure (a.pageWordOff + a.bitInPage / a.w)
    let bOff ← pure (a.bitInPage % a.w)
    writeBitSliceGenProg (((a.base, (wOff, bOff)), (a.width, a.w)), val)

/-- Exact result of `readPageSliceGenProg`. -/
@[simp] theorem clientResult_readPageSliceGenProg (a : PageSliceAddr) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readPageSliceGenProg a) =
      readBitSlice a.base a.wordOff a.bitOff a.width a.w s.mem := by
  simp [readPageSliceGenProg, PageSliceAddr.wordOff, PageSliceAddr.bitOff]

/-- `readPageSliceGenProg` preserves the memory state. -/
theorem clientState_readPageSliceGenProg (a : PageSliceAddr) (s : Memory.State) :
    (Memory.spec 0).clientState s (readPageSliceGenProg a) = s :=
  clientState_readBitSliceGenProg _ s

/-- `readPageSliceGenProg` issues exactly `2` memory operations. -/
@[simp] theorem memoryCost_readPageSliceGenProg (a : PageSliceAddr) (s : Memory.State) :
    memoryCost (readPageSliceGenProg a) s = 2 :=
  memoryCost_readBitSliceGenProg _ s

/-- `writePageSliceGenProg` updates memory via `writeBitSlice` and preserves `s.frontier`. -/
theorem clientState_writePageSliceGenProg (a : PageSliceAddr) (val : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (writePageSliceGenProg (a, val)) =
      { mem := writeBitSlice a.base a.wordOff a.bitOff a.width a.w s.mem val,
        frontier := s.frontier } :=
  clientState_writeBitSliceGenProg a.base a.wordOff a.bitOff a.width a.w val s

/-- `writePageSliceGenProg` issues exactly `4` memory operations. -/
@[simp] theorem memoryCost_writePageSliceGenProg (a : PageSliceAddr) (val : ℕ) (s : Memory.State) :
    memoryCost (writePageSliceGenProg (a, val)) s = 4 :=
  memoryCost_writeBitSliceGenProg _ s

/-- Precondition for `readPageSliceGenProg`. -/
@[expose] def ReadPageSlicePre (w : ℕ) (a : PageSliceAddr) (s : Memory.State) : Prop :=
  a.w = w ∧ a.Valid s

/-- Precondition for `writePageSliceGenProg`. -/
@[expose] def WritePageSlicePre (w : ℕ) (p : PageSliceAddr × ℕ) (s : Memory.State) : Prop :=
  p.1.w = w ∧ p.1.Valid s

private theorem pageSlice_word_bounds {a : PageSliceAddr} {s : Memory.State}
    (hval : a.Valid s) (hfr : Fits a.w s.frontier) (hin2 : Fits a.w a.bitInPage) :
    a.w ≠ 0 ∧ a.bitInPage / a.w < 2 ^ a.w ∧ a.pageWordOff + a.bitInPage / a.w < 2 ^ a.w ∧
      a.bitInPage % a.w < 2 ^ a.w ∧
      ReadBitSlicePre a.w ((a.base, (a.wordOff, a.bitOff)), (a.width, a.w)) s := by
  have hbd := hval.in_bounds
  exact ⟨hval.w_pos.ne', (Nat.div_le_self _ _).trans_lt hin2,
    hfr.of_le (by
      unfold PageSliceAddr.wordOff at hbd
      omega),
    (Nat.mod_lt _ hval.w_pos).trans (@Nat.lt_two_pow_self a.w),
    ⟨hval.w_pos, rfl, hval.width_le, Nat.mod_lt _ hval.w_pos, hbd⟩⟩

/-- Uniform frontier-bounded `RealizesBounded .exact` certificate for `readPageSliceGenProg`. -/
theorem realizesBounded_readPageSliceGen :
    RealizesBounded .exact readPageSliceGenProg pageSliceAddrWords (WordEncoding.encode (α := ℕ))
      ReadPageSlicePre (fun _ _ => 0) := by
  have hrbs := realizesBounded_readBitSliceGen
  realize
  all_goals (
    obtain ⟨hwEq, hval⟩ := h
    subst hwEq
    have h2 : Fits d.w d.bitInPage := by simpa using hwords 2
    have hb := pageSlice_word_bounds hval hmem.frontier_fits h2)
  all_goals first
    | exact hb.1
    | exact hb.2.2.1
    | exact hb.2.2.2.2

/-- Uniform frontier-bounded `RealizesBounded .exact` certificate for `writePageSliceGenProg`. -/
theorem realizesBounded_writePageSliceGen :
    RealizesBounded .exact writePageSliceGenProg
      (appendWords pageSliceAddrWords wordWords) (WordEncoding.encode (α := Unit))
      WritePageSlicePre (fun _ _ => 0) := by
  have hwbs := realizesBounded_writeBitSliceGen
  realize
  all_goals (
    rcases d with ⟨a, val⟩
    obtain ⟨hwEq, hval⟩ := h
    subst hwEq
    have h2 : Fits a.w a.bitInPage := by
      have h2' := hwords 2
      dsimp only [appendWords, Fin.appendEquiv, Fin.append, Fin.addCases, pageSliceAddrWords,
        Function.Embedding.coeFn_mk] at h2'
      exact h2'
    have hb := pageSlice_word_bounds hval hmem.frontier_fits h2)
  all_goals first
    | exact hb.1
    | exact hb.2.2.1
    | exact hb.2.2.2.2

/-- `Memory.FramedTriple` specification for `readPageSliceGenProg`. -/
theorem framedTriple_readPageSliceGen (a : PageSliceAddr) (s : Memory.State)
    (hpre : a.Valid s) :
    Memory.FramedTriple a.w s (readPageSliceGenProg a) 2 ∅ fun res s' =>
      s' = s ∧ res = readBitSlice a.base a.wordOff a.bitOff a.width a.w s.mem := by
  refine (Memory.FramedTriple.of_readOnly (w := a.w) (validHistory_readBitSliceGen hpre.in_bounds)
    (clientState_readPageSliceGenProg a s) (clientResult_readPageSliceGenProg a s)
    (memoryCost_readPageSliceGenProg a s).le).mono le_rfl fun _ _ ⟨hr, ht⟩ => ⟨ht, hr⟩

private theorem writeBitSlice_eq_outside {base wOff bOff k w : ℕ} {mem : ℕ → ℕ} {val addr : ℕ}
    (ha : ¬(base + wOff ≤ addr ∧ addr < base + wOff + 2)) :
    writeBitSlice base wOff bOff k w mem val addr = mem addr := by
  unfold writeBitSlice
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- `Memory.FramedTriple` specification for `writePageSliceGenProg` confined to
`Set.Ico (a.base + a.wordOff) (a.base + a.wordOff + a.touchedWords)`. -/
theorem framedTriple_writePageSliceGen (a : PageSliceAddr) (val : ℕ) (s : Memory.State)
    (hwf : Memory.WellFormed a.w s) (hpre : a.Valid s) :
    Memory.FramedTriple a.w s (writePageSliceGenProg (a, val)) 4
      (Set.Ico (a.base + a.wordOff) (a.base + a.wordOff + a.touchedWords)) fun _ s' =>
        s' = ⟨writeBitSlice a.base a.wordOff a.bitOff a.width a.w s.mem val, s.frontier⟩ := by
  rw [framedTriple_iff_realization]
  have hst := clientState_writePageSliceGenProg a val s
  refine ⟨validHistory_writeBitSliceGen hwf
    ⟨hpre.w_pos, rfl, hpre.width_le, Nat.mod_lt _ hpre.w_pos, hpre.in_bounds⟩, by simp,
    ⟨by rw [hst], fun addr _ hnot => ?_⟩, hst⟩
  rw [hst]
  exact writeBitSlice_eq_outside fun hmem => hnot (by
    simpa [Set.mem_Ico, PageSliceAddr.touchedWords] using hmem)

end Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

end
