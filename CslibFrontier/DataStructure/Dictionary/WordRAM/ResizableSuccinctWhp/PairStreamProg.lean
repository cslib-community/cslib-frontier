/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Params
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Accessors
import Mathlib.Tactic.Ring

/-!
# Overflow-Free 2-Slice Pair Streams and Pair-Access `Memory.Prog` Primitives

This module is an intermediate building block toward the resizable succinct high-probability
dynamic dictionary tracked by `#3167` and `#5356`, motivated by [Bender, Farach-Colton,
J. Kuszmaul, and W. Kuszmaul, SOSA 2024][BenderFarachColtonKuszmaulKuszmaul2024].
All definitions and theorems in this module are **original** adaptations to overflow-free 2-slice
`(q_bits, v_bits)` dense pair streams on the Resizable Word RAM.

When `V = 2 ^ w` and `U > 2 ^ (w - 1)`, `keyBits U = w` and `valBits V = w`, so the combined item
width `keyBits U + valBits V = 2 * w` exceeds a single `w`-bit word. Packing each `(q, v)` pair as
two adjacent slices of widths `q_bits ≤ w` and `v_bits ≤ w` via `ResizableSuccinct.wOffQ`,
`ResizableSuccinct.wOffV`, `ResizableSuccinct.pairQuotAt`, `ResizableSuccinct.pairValAt`,
`ResizableSuccinct.writePairQuot`, and `ResizableSuccinct.writePairVal` keeps every bit-slice
access within `[0, w]` bits while using `packedWords n (q_bits + v_bits) w` words, and satisfies
strict word disjointness across any index pair `idx < idx'` whenever `q_lo + v_lo ≤ q_hi + v_hi`
and `A_lo + 2 ≤ A_hi` (`splitPair_word_lt`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.writePair`: combined 2-slice
  `(q_bits, v_bits)` pair write built on `BitPackedArray.packedWords`,
  `ResizableSuccinct.pairQuotAt`, `pairValAt`, `writePairQuot`, and `writePairVal`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PairStreamCfg`, `encPairStreamCfg`,
  `SplitPairCfg`, `encSplitPairCfg`: `word_enc_structure`-encoded pair-stream and split-pair
  configurations.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.splitPairRead`, `slideUpPair`,
  `slideDownPair`: split-pair array read and single-item Phase 1 / Phase 3 slide transitions.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.readPairGenProg`,
  `writePairGenProg`, `ReadPairPre`: parameter-free (`¬ReadsWidth`) `Memory.Prog` pair accessors.

## Main results

* `splitPair_word_lt`, `splitPair_slideUpPair`, `splitPair_slideDownPair`: strict word disjointness
  and lossless Phase 1 / Phase 3 sliding for 2-slice `(q_bits, v_bits)` streams (`V ≤ 2 ^ w`).
* `realizesBounded_readPairGen`, `realizesBounded_writePairGen`: parameter-free
  `RealizesBounded .exact` (`¬ReadsWidth`) certificates.
* `readPairGenProg_framedTriple`, `writePairGenProg_framedTriple`, `wellFormed_writePair`:
  `Memory.FramedTriple` correctness, cost (`4` and `8` memory operations), unconditional
  well-formedness transfer, and frame specifications.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made
  Simple*][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: Overflow-Free 2-Slice `(q_bits, v_bits)` Dense Pair Stream -/

/-- Pure write of `(q, v)` at slot `d` at `itemBase`. -/
@[expose] def writePair (itemBase q_bits v_bits w : ℕ) (mem : ℕ → ℕ) (d q v : ℕ) : ℕ → ℕ :=
  writePairVal itemBase q_bits v_bits w (writePairQuot itemBase q_bits v_bits w mem d q) d v

/-- Reading the quotient field at `d` after `writePair` returns `q` when `q < 2 ^ q_bits`. -/
@[simp] theorem pairQuotAt_writePair_self {itemBase q_bits v_bits w d q v : ℕ} (hw : 0 < w)
    (mem : ℕ → ℕ) (hq : q < 2 ^ q_bits) :
    pairQuotAt itemBase q_bits v_bits w (writePair itemBase q_bits v_bits w mem d q v) d = q := by
  unfold writePair
  rw [pairQuotAt_writePairVal hw, pairQuotAt_writePairQuot_self mem hq]

/-- Reading the value field at `d` after `writePair` returns `v` when `v < 2 ^ v_bits`. -/
@[simp] theorem pairValAt_writePair_self {itemBase q_bits v_bits w d q v : ℕ}
    (mem : ℕ → ℕ) (hv : v < 2 ^ v_bits) :
    pairValAt itemBase q_bits v_bits w (writePair itemBase q_bits v_bits w mem d q v) d = v :=
  pairValAt_writePairVal_self _ hv

/-- Writing `(q, v)` at slot `d` preserves the quotient field at every slot `d' ≠ d`. -/
theorem pairQuotAt_writePair_of_ne {itemBase q_bits v_bits w d d' q v : ℕ} (hw : 0 < w)
    (mem : ℕ → ℕ) (hne : d' ≠ d) :
    pairQuotAt itemBase q_bits v_bits w (writePair itemBase q_bits v_bits w mem d q v) d' =
      pairQuotAt itemBase q_bits v_bits w mem d' := by
  unfold writePair
  rw [pairQuotAt_writePairVal hw, pairQuotAt_writePairQuot_of_ne hw mem hne]

/-- Writing `(q, v)` at slot `d` preserves the value field at every slot `d' ≠ d`. -/
theorem pairValAt_writePair_of_ne {itemBase q_bits v_bits w d d' q v : ℕ} (hw : 0 < w)
    (mem : ℕ → ℕ) (hne : d' ≠ d) :
    pairValAt itemBase q_bits v_bits w (writePair itemBase q_bits v_bits w mem d q v) d' =
      pairValAt itemBase q_bits v_bits w mem d' := by
  unfold writePair
  rw [pairValAt_writePairVal_of_ne hw _ hne, pairValAt_writePairQuot hw]

private theorem writePair_apply_of_outside {itemBase q_bits v_bits w d q v addr : ℕ} (mem : ℕ → ℕ)
    (hout : addr < itemBase + wOffQ q_bits v_bits w d ∨
      itemBase + wOffV q_bits v_bits w d + 1 < addr) :
    writePair itemBase q_bits v_bits w mem d q v addr = mem addr := by
  have hle : wOffQ q_bits v_bits w d ≤ wOffV q_bits v_bits w d := Nat.le_add_right _ _
  unfold writePair writePairVal writePairQuot writeBitSlice
  dsimp only
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- `writePair` at slot `d < n` leaves every word address outside
`[itemBase, itemBase + packedWords n (q_bits + v_bits) w)` unchanged. -/
theorem writePair_outside {itemBase n q_bits v_bits w d q v addr : ℕ} (hw : 0 < w) (hd : d < n)
    (mem : ℕ → ℕ)
    (haddr : ¬(itemBase ≤ addr ∧ addr < itemBase + packedWords n (q_bits + v_bits) w)) :
    writePair itemBase q_bits v_bits w mem d q v addr = mem addr := by
  have hltV := wOffV_add_one_lt_packedWords (q_bits := q_bits) (v_bits := v_bits) hw hd
  exact writePair_apply_of_outside mem (by omega)

/-- **Strict Split-Pair Word Disjointness (`splitPair_word_lt`).**
Whenever `0 < w`, `q_lo + v_lo ≤ q_hi + v_hi`, `A_lo + 2 ≤ A_hi`, and `idx < idx'`, every word
accessed by slot `idx` at `(A_lo, q_lo, v_lo)` lies strictly below every word accessed by slot
`idx'` at `(A_hi, q_hi, v_hi)`, across all `V ≤ 2 ^ w` (including `V = 2 ^ w`). -/
theorem splitPair_word_lt {A_lo q_lo v_lo A_hi q_hi v_hi w idx idx' : ℕ}
    (hw : 0 < w) (hsum : q_lo + v_lo ≤ q_hi + v_hi) (hA : A_lo + 2 ≤ A_hi)
    (hidx : idx < idx') :
    A_lo + wOffV q_lo v_lo w idx + 1 < A_hi + wOffQ q_hi v_hi w idx' := by
  rw [wOffV_eq_div hw, wOffQ_eq_div hw]
  have hbit : idx * (q_lo + v_lo) + q_lo ≤ idx' * (q_hi + v_hi) := by
    calc idx * (q_lo + v_lo) + q_lo
        ≤ idx * (q_lo + v_lo) + (q_lo + v_lo) := Nat.add_le_add_left (Nat.le_add_right _ _) _
      _ = (idx + 1) * (q_lo + v_lo) := by ring
      _ ≤ idx' * (q_lo + v_lo) := Nat.mul_le_mul_right _ hidx
      _ ≤ idx' * (q_hi + v_hi) := Nat.mul_le_mul_left _ hsum
  have hdiv := Nat.div_le_div_right (c := w) hbit
  omega

/-- Named configuration for a 2-slice `(qBits, vBits)` split pair stream. -/
structure SplitPairCfg where
  /-- Base word address of the low (`< s_split`) pair slice. -/
  baseLo : ℕ
  /-- Quotient bit-width in the low pair slice. -/
  qBitsLo : ℕ
  /-- Value bit-width in the low pair slice. -/
  vBitsLo : ℕ
  /-- Base word address of the high (`≥ s_split`) pair slice. -/
  baseHi : ℕ
  /-- Quotient bit-width in the high pair slice. -/
  qBitsHi : ℕ
  /-- Value bit-width in the high pair slice. -/
  vBitsHi : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ

/-- Faithful 7-word register encoding of `SplitPairCfg`: slot 0 `baseLo`, slot 1 `qBitsLo`,
slot 2 `vBitsLo`, slot 3 `baseHi`, slot 4 `qBitsHi`, slot 5 `vBitsHi`, slot 6 `w`. -/
word_enc_structure encSplitPairCfg : SplitPairCfg where
  baseLo : wordWords, qBitsLo : wordWords, vBitsLo : wordWords,
  baseHi : wordWords, qBitsHi : wordWords, vBitsHi : wordWords, w : wordWords

instance : WordEncoding SplitPairCfg := ⟨7, encSplitPairCfg⟩

/-- Read `(q, v)` from a split 2-slice pair stream at `s_split`. -/
@[expose] def splitPairRead (cfg : SplitPairCfg) (s_split : ℕ) (mem : ℕ → ℕ) (idx : ℕ) : ℕ × ℕ :=
  if idx < s_split then
    (pairQuotAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem idx,
      pairValAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem idx)
  else
    (pairQuotAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem idx,
      pairValAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem idx)

/-- Phase 1 single-item upward slide for a 2-slice `(q_bits, v_bits)` pair stream. -/
@[expose] def slideUpPair (cfg : SplitPairCfg) (s_split : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let q := pairQuotAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem (s_split - 1)
  let v := pairValAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem (s_split - 1)
  writePair cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem (s_split - 1) q v

/-- Phase 3 single-item downward slide for a 2-slice `(q_bits, v_bits)` pair stream. -/
@[expose] def slideDownPair (cfg : SplitPairCfg) (s_split : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let q := pairQuotAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem s_split
  let v := pairValAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem s_split
  writePair cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem s_split q v

private theorem pair_eq_of_writePair_outside {b₁ q₁ v₁ b₂ q₂ v₂ w d₁ d₂ q v : ℕ} (mem : ℕ → ℕ)
    (hdisj : b₁ + wOffV q₁ v₁ w d₁ + 1 < b₂ + wOffQ q₂ v₂ w d₂ ∨
      b₂ + wOffV q₂ v₂ w d₂ + 1 < b₁ + wOffQ q₁ v₁ w d₁) :
    (pairQuotAt b₁ q₁ v₁ w (writePair b₂ q₂ v₂ w mem d₂ q v) d₁,
      pairValAt b₁ q₁ v₁ w (writePair b₂ q₂ v₂ w mem d₂ q v) d₁) =
    (pairQuotAt b₁ q₁ v₁ w mem d₁, pairValAt b₁ q₁ v₁ w mem d₁) := by
  have hle₁ : wOffQ q₁ v₁ w d₁ ≤ wOffV q₁ v₁ w d₁ := Nat.le_add_right _ _
  have hstep : ∀ wOff bOff k, wOffQ q₁ v₁ w d₁ ≤ wOff → wOff ≤ wOffV q₁ v₁ w d₁ →
      readBitSlice b₁ wOff bOff k w (writePair b₂ q₂ v₂ w mem d₂ q v) =
        readBitSlice b₁ wOff bOff k w mem := fun wOff bOff k hlo hhi => by
    unfold readBitSlice
    dsimp only
    rcases hdisj with h | h
    · rw [writePair_apply_of_outside mem (Or.inl (by omega)),
        writePair_apply_of_outside mem (Or.inl (by omega))]
    · rw [writePair_apply_of_outside mem (Or.inr (by omega)),
        writePair_apply_of_outside mem (Or.inr (by omega))]
  exact Prod.ext (hstep _ _ _ le_rfl hle₁) (hstep _ _ _ hle₁ le_rfl)

/-- **Phase 1 Lossless Upward Pair Slide (`splitPair_slideUpPair`).** -/
theorem splitPair_slideUpPair {cfg : SplitPairCfg} {s_split : ℕ}
    (hw : 0 < cfg.w) (hq_le : cfg.qBitsLo ≤ cfg.qBitsHi) (hv_le : cfg.vBitsLo ≤ cfg.vBitsHi)
    (hA : cfg.baseLo + 2 ≤ cfg.baseHi) (hs : 0 < s_split)
    (mem : ℕ → ℕ) (idx : ℕ) :
    splitPairRead cfg (s_split - 1) (slideUpPair cfg s_split mem) idx =
      splitPairRead cfg s_split mem idx := by
  have hsum : cfg.qBitsLo + cfg.vBitsLo ≤ cfg.qBitsHi + cfg.vBitsHi := Nat.add_le_add hq_le hv_le
  unfold splitPairRead slideUpPair
  dsimp only
  by_cases hlt : idx < s_split - 1
  · have hlt' : idx < s_split := by omega
    rw [ite_eq_left hlt, ite_eq_left hlt']
    exact pair_eq_of_writePair_outside mem (Or.inl (splitPair_word_lt hw hsum hA hlt))
  · by_cases heq : idx = s_split - 1
    · subst idx
      have hlt' : s_split - 1 < s_split := by omega
      rw [ite_eq_right (lt_irrefl _), ite_eq_left hlt']
      have hq_lt : pairQuotAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem (s_split - 1) <
          2 ^ cfg.qBitsHi :=
        (pairQuotAt_lt ..).trans_le (Nat.pow_le_pow_right (by decide) hq_le)
      have hv_lt : pairValAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem (s_split - 1) <
          2 ^ cfg.vBitsHi :=
        (pairValAt_lt ..).trans_le (Nat.pow_le_pow_right (by decide) hv_le)
      exact Prod.ext (pairQuotAt_writePair_self hw mem hq_lt) (pairValAt_writePair_self mem hv_lt)
    · have hgt : ¬(idx < s_split) := by omega
      rw [ite_eq_right hlt, ite_eq_right hgt]
      exact Prod.ext
        (pairQuotAt_writePair_of_ne hw mem heq)
        (pairValAt_writePair_of_ne hw mem heq)

/-- **Phase 3 Lossless Downward Pair Slide (`splitPair_slideDownPair`).** -/
theorem splitPair_slideDownPair {cfg : SplitPairCfg} {s_split : ℕ}
    (hw : 0 < cfg.w) (hsum : cfg.qBitsLo + cfg.vBitsLo ≤ cfg.qBitsHi + cfg.vBitsHi)
    (hA : cfg.baseLo + 2 ≤ cfg.baseHi)
    (mem : ℕ → ℕ)
    (hq_fit : pairQuotAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem s_split < 2 ^ cfg.qBitsLo)
    (hv_fit : pairValAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem s_split < 2 ^ cfg.vBitsLo)
    (idx : ℕ) :
    splitPairRead cfg (s_split + 1) (slideDownPair cfg s_split mem) idx =
      splitPairRead cfg s_split mem idx := by
  unfold splitPairRead slideDownPair
  dsimp only
  by_cases hlt : idx < s_split
  · have hlt1 : idx < s_split + 1 := by omega
    rw [ite_eq_left hlt1, ite_eq_left hlt]
    exact Prod.ext
      (pairQuotAt_writePair_of_ne hw mem (Nat.ne_of_lt hlt))
      (pairValAt_writePair_of_ne hw mem (Nat.ne_of_lt hlt))
  · by_cases heq : idx = s_split
    · subst idx
      rw [ite_eq_left (Nat.lt_succ_self s_split), ite_eq_right (lt_irrefl _)]
      exact Prod.ext (pairQuotAt_writePair_self hw mem hq_fit)
        (pairValAt_writePair_self mem hv_fit)
    · have hgt1 : ¬(idx < s_split + 1) := by omega
      rw [ite_eq_right hgt1, ite_eq_right hlt]
      exact pair_eq_of_writePair_outside mem
        (Or.inr (splitPair_word_lt hw hsum hA (by omega)))

/-! ## Section 2: `Memory.Prog` 2-Slice Pair Accessors via `RealizesBounded` and `FramedTriple` -/

/-- Named configuration for a single 2-slice `(qBits, vBits)` pair stream. -/
structure PairStreamCfg where
  /-- Base word address of the pair stream. -/
  itemBase : ℕ
  /-- First-slice (quotient or key) bit-width `≤ w`. -/
  qBits : ℕ
  /-- Second-slice (value) bit-width `≤ w`. -/
  vBits : ℕ
  /-- Ambient machine word bit-width `w`. -/
  w : ℕ

/-- Faithful 4-word register encoding of `PairStreamCfg`: slot 0 `itemBase`, slot 1 `qBits`,
slot 2 `vBits`, slot 3 `w`. -/
word_enc_structure encPairStreamCfg : PairStreamCfg where
  itemBase : wordWords, qBits : wordWords, vBits : wordWords, w : wordWords

instance : WordEncoding PairStreamCfg := ⟨4, encPairStreamCfg⟩

private theorem pairSlice_bounds {w itemBase q_bits v_bits idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hq : q_bits ≤ w) (hv : v_bits ≤ w) (hfr_fit : Fits w s.frontier)
    (hfr : itemBase + wOffV q_bits v_bits w idx + 1 < s.frontier) :
    CompQOffsetPre w (((q_bits, v_bits), w), idx) s ∧
    bOffQ q_bits v_bits w idx < w ∧
    bOffV q_bits v_bits w idx < w ∧
    bOffQ q_bits v_bits w idx + q_bits < 2 ^ w ∧
    itemBase + wOffQ q_bits v_bits w idx + 1 < s.frontier ∧
    wOffQ q_bits v_bits w idx + (bOffQ q_bits v_bits w idx + q_bits) / w < 2 ^ w := by
  have hleQV : wOffQ q_bits v_bits w idx ≤ wOffV q_bits v_bits w idx := Nat.le_add_right _ _
  have hbQ := bOffQ_lt (q_bits := q_bits) (v_bits := v_bits) (d := idx) hw
  have hbV := bOffV_lt (q_bits := q_bits) (v_bits := v_bits) (d := idx) hw
  have h2w : 2 * w ≤ 2 ^ w := Nat.mul_le_pow (a := 2) (by decide) w
  refine ⟨⟨hw, rfl, hq, hv, lt_of_le_of_lt (by omega) hfr_fit⟩, hbQ, hbV, by omega, by omega, ?_⟩
  have hle_fr : wOffQ q_bits v_bits w idx + (bOffQ q_bits v_bits w idx + q_bits) / w <
      s.frontier := by
    unfold wOffV at hfr
    omega
  exact hle_fr.trans hfr_fit

/-- Read `(pairQuotAt, pairValAt)` at index `d` from `cfg : PairStreamCfg` in `Memory.Prog`
(`4` memory reads, `¬ReadsWidth`). -/
def readPairGenProg : PairStreamCfg × ℕ → Memory.Prog (ℕ × ℕ)
  | (cfg, d) => do
    let wbQ ← compQOffsetProg (((cfg.qBits, cfg.vBits), cfg.w), d)
    let wOffQVal ← pure wbQ.1
    let bOffQVal ← pure wbQ.2
    let q ← readBitSliceGenProg ((cfg.itemBase, (wOffQVal, bOffQVal)), (cfg.qBits, cfg.w))
    let bsum ← pure (bOffQVal + cfg.qBits)
    let wOffVVal ← pure (wOffQVal + bsum / cfg.w)
    let bOffVVal ← pure (bsum % cfg.w)
    let v ← readBitSliceGenProg ((cfg.itemBase, (wOffVVal, bOffVVal)), (cfg.vBits, cfg.w))
    pure (q, v)

/-- `readPairGenProg` returns `(pairQuotAt, pairValAt)`. -/
@[simp] theorem clientResult_readPairGenProg (cfg : PairStreamCfg) (d : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readPairGenProg (cfg, d)) =
      (pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d,
        pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d) := by
  unfold readPairGenProg
  simp only [pure_bind]
  rw [StateTransitionSpec.clientResult_bind, clientState_compQOffsetProg,
    clientResult_compQOffsetProg, StateTransitionSpec.clientResult_bind,
    clientState_readBitSliceGenProg, clientResult_readBitSliceGenProg,
    StateTransitionSpec.clientResult_bind, clientState_readBitSliceGenProg,
    clientResult_readBitSliceGenProg, StateTransitionSpec.clientResult_pure]
  rfl

/-- `readPairGenProg` leaves the memory state unchanged. -/
theorem clientState_readPairGenProg (x : PairStreamCfg × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readPairGenProg x) = s := by
  rcases x with ⟨cfg, d⟩
  unfold readPairGenProg
  simp only [pure_bind]
  rw [StateTransitionSpec.clientState_bind, clientState_compQOffsetProg,
    StateTransitionSpec.clientState_bind, clientState_readBitSliceGenProg,
    StateTransitionSpec.clientState_bind, clientState_readBitSliceGenProg]
  rfl

/-- `readPairGenProg` issues exactly `4` memory operations. -/
@[simp] theorem memoryCost_readPairGenProg (x : PairStreamCfg × ℕ) (s : Memory.State) :
    memoryCost (readPairGenProg x) s = 4 := by
  rcases x with ⟨cfg, d⟩
  unfold readPairGenProg
  simp only [pure_bind, Realization.memoryCost_bind', memoryCost_compQOffsetProg,
    memoryCost_readBitSliceGenProg, memoryCost_pure]

/-- Precondition for `readPairGenProg` (and `writePairGenProg`). -/
@[expose] def ReadPairPre (w : ℕ) : PairStreamCfg × ℕ → Memory.State → Prop
  | (cfg, d), s =>
    0 < w ∧ w = cfg.w ∧ cfg.qBits ≤ w ∧ cfg.vBits ≤ w ∧
      cfg.itemBase + wOffV cfg.qBits cfg.vBits w d + 1 < s.frontier

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for `readPairGenProg`. -/
theorem realizesBounded_readPairGen :
    RealizesBounded .exact readPairGenProg
      (WordEncoding.encode (α := PairStreamCfg × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      ReadPairPre (fun _ _ => 0) := by
  have hqo := realizesBounded_compQOffset
  have hrbs := realizesBounded_readBitSliceGen
  realize
  all_goals (
    rcases d with ⟨cfg, idx⟩
    obtain ⟨hw, hwVal, hq, hv, hfr⟩ := h
    subst hwVal
    dsimp only at *
    try simp only [StateTransitionSpec.clientState, clientResult_compQOffsetProg,
      runClient_state_compQOffsetProg, runClient_state_readBitSliceGenProg] at *
    obtain ⟨hco, hbQ, hbV, hbsum, hfrQ, hwV_fit⟩ :=
      pairSlice_bounds hw hq hv hmem.frontier_fits hfr)
  · exact hco
  · exact ⟨hw, rfl, hq, hbQ, hfrQ⟩
  all_goals first
    | exact hbsum
    | exact hw.ne'
    | exact hwV_fit
    | exact ⟨hw, rfl, hv, hbV, hfr⟩

/-- Framed triple specification for `readPairGenProg` (`cost = 4`, `S = ∅`, unchanged state). -/
theorem readPairGenProg_framedTriple {cfg : PairStreamCfg} {d : ℕ} {s : Memory.State}
    (hfr : cfg.itemBase + wOffV cfg.qBits cfg.vBits cfg.w d + 1 < s.frontier) :
    Memory.FramedTriple cfg.w s (readPairGenProg (cfg, d)) 4 ∅ fun r t =>
      r = (pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d,
        pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d) ∧ t = s := by
  have hvh : (Memory.spec cfg.w).ValidHistory s
      ((Memory.spec cfg.w).clientHistory s (readPairGenProg (cfg, d))) := by
    have hleQV : wOffQ cfg.qBits cfg.vBits cfg.w d ≤ wOffV cfg.qBits cfg.vBits cfg.w d :=
      Nat.le_add_right _ _
    unfold readPairGenProg
    simp only [pure_bind]
    refine validHistory_bind_step (validHistory_compQOffset _ _ _) ?_
    rw [clientState_compQOffsetProg, clientResult_compQOffsetProg]
    refine validHistory_bind_step (validHistory_readBitSliceGen (by omega)) ?_
    rw [clientState_readBitSliceGenProg]
    refine validHistory_bind_step (validHistory_readBitSliceGen hfr) (validHistory_pure ..)
  exact Memory.FramedTriple.of_readOnly hvh (clientState_readPairGenProg (cfg, d) s)
    (clientResult_readPairGenProg cfg d s) (memoryCost_readPairGenProg (cfg, d) s).le

/-- Write `(q, v)` at index `d` into `cfg : PairStreamCfg` in `Memory.Prog`
(`8` memory ops, `¬ReadsWidth`). -/
def writePairGenProg : (PairStreamCfg × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((cfg, d), (q, v)) => do
    let wbQ ← compQOffsetProg (((cfg.qBits, cfg.vBits), cfg.w), d)
    let wOffQVal ← pure wbQ.1
    let bOffQVal ← pure wbQ.2
    writeBitSliceGenProg (((cfg.itemBase, (wOffQVal, bOffQVal)), (cfg.qBits, cfg.w)), q)
    let bsum ← pure (bOffQVal + cfg.qBits)
    let wOffVVal ← pure (wOffQVal + bsum / cfg.w)
    let bOffVVal ← pure (bsum % cfg.w)
    writeBitSliceGenProg (((cfg.itemBase, (wOffVVal, bOffVVal)), (cfg.vBits, cfg.w)), v)

/-- `writePairGenProg` updates memory via `writePair` and preserves `s.frontier`. -/
theorem clientState_writePairGenProg (cfg : PairStreamCfg) (d q v : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (writePairGenProg ((cfg, d), (q, v))) =
      { mem := writePair cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d q v,
        frontier := s.frontier } := by
  unfold writePairGenProg
  simp only [pure_bind]
  rw [StateTransitionSpec.clientState_bind, clientState_compQOffsetProg,
    clientResult_compQOffsetProg, StateTransitionSpec.clientState_bind,
    clientState_writeBitSliceGenProg, clientState_writeBitSliceGenProg]
  rfl

/-- `writePairGenProg` issues exactly `8` memory operations. -/
@[simp] theorem memoryCost_writePairGenProg
    (x : (PairStreamCfg × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (writePairGenProg x) s = 8 := by
  rcases x with ⟨⟨cfg, d⟩, ⟨q, v⟩⟩
  simp only [writePairGenProg, pure_bind, Realization.memoryCost_bind',
    memoryCost_compQOffsetProg, memoryCost_writeBitSliceGenProg]

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for `writePairGenProg`. -/
theorem realizesBounded_writePairGen :
    RealizesBounded .exact writePairGenProg
      (WordEncoding.encode (α := (PairStreamCfg × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((cfg, d), _) s => ReadPairPre w (cfg, d) s) (fun _ _ => 0) := by
  have hqo := realizesBounded_compQOffset
  have hwbs := realizesBounded_writeBitSliceGen
  realize
  all_goals (
    rcases d with ⟨⟨cfg, idx⟩, ⟨q, v⟩⟩
    obtain ⟨hw, hwVal, hq, hv, hfr⟩ := h
    subst hwVal
    dsimp only at *
    try simp only [StateTransitionSpec.clientState, clientResult_compQOffsetProg,
      runClient_state_compQOffsetProg, runClient_state_writeBitSliceGenProg] at *
    obtain ⟨hco, hbQ, hbV, hbsum, hfrQ, hwV_fit⟩ :=
      pairSlice_bounds hw hq hv hmem.frontier_fits hfr)
  · exact hco
  · exact ⟨hw, rfl, hq, hbQ, hfrQ⟩
  all_goals first
    | exact hbsum
    | exact hw.ne'
    | exact hwV_fit
    | exact ⟨hw, rfl, hv, hbV, hfr⟩

/-- Framed triple specification for `writePairGenProg` (`cost = 8`, modifying at most
`[itemBase, itemBase + packedWords n (qBits + vBits) w)`). -/
theorem writePairGenProg_framedTriple {cfg : PairStreamCfg} {n d q v : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed cfg.w s)
    (hw : 0 < cfg.w) (hq : cfg.qBits ≤ cfg.w) (hv : cfg.vBits ≤ cfg.w) (hd : d < n)
    (hfr : cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w ≤ s.frontier) :
    Memory.FramedTriple cfg.w s (writePairGenProg ((cfg, d), (q, v))) 8
      (Set.Ico cfg.itemBase (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w))
      fun r t => r = () ∧
        t = { mem := writePair cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d q v,
              frontier := s.frontier } := by
  have hltQ := wOffQ_add_one_lt_packedWords (q_bits := cfg.qBits) (v_bits := cfg.vBits) hw hd
  have hltV := wOffV_add_one_lt_packedWords (q_bits := cfg.qBits) (v_bits := cfg.vBits) hw hd
  have hvh : (Memory.spec cfg.w).ValidHistory s
      ((Memory.spec cfg.w).clientHistory s (writePairGenProg ((cfg, d), (q, v)))) := by
    unfold writePairGenProg
    simp only [pure_bind]
    refine validHistory_bind_step (validHistory_compQOffset _ _ _) ?_
    rw [clientState_compQOffsetProg, clientResult_compQOffsetProg]
    have hv1 : (Memory.spec cfg.w).ValidHistory s ((Memory.spec cfg.w).clientHistory s
        (writeBitSliceGenProg (((cfg.itemBase, (wOffQ cfg.qBits cfg.vBits cfg.w d,
          bOffQ cfg.qBits cfg.vBits cfg.w d)), (cfg.qBits, cfg.w)), q))) :=
      validHistory_writeBitSliceGen hwf ⟨hw, rfl, hq, bOffQ_lt hw, by omega⟩
    refine validHistory_bind_step hv1 ?_
    have hwf1 := wellFormed_clientState hwf hv1
    rw [clientState_writeBitSliceGenProg] at hwf1 ⊢
    have hfrV : cfg.itemBase + (wOffQ cfg.qBits cfg.vBits cfg.w d +
        (bOffQ cfg.qBits cfg.vBits cfg.w d + cfg.qBits) / cfg.w) + 1 < s.frontier := by
      unfold wOffV at hltV
      omega
    exact validHistory_writeBitSliceGen hwf1 ⟨hw, rfl, hv, bOffV_lt hw, hfrV⟩
  refine framedTriple_iff_realization.mpr ⟨hvh, (memoryCost_writePairGenProg _ s).le, ?_,
    rfl, clientState_writePairGenProg cfg d q v s⟩
  rw [clientState_writePairGenProg]
  refine ⟨le_rfl, fun a _ ha => writePair_outside hw hd s.mem ?_⟩
  simpa only [Set.mem_Ico] using ha

/-- Writing a pair at slot `d` via `writePair` preserves `Memory.WellFormed` unconditionally
whenever `cfg.qBits ≤ cfg.w` and `cfg.vBits ≤ cfg.w`. -/
theorem wellFormed_writePair {cfg : PairStreamCfg} {d q v : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed cfg.w s)
    (hq : cfg.qBits ≤ cfg.w) (hv : cfg.vBits ≤ cfg.w) :
    Memory.WellFormed cfg.w
      ⟨writePair cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d q v, s.frontier⟩ :=
  ⟨hwf.frontier_fits, fun addr =>
    writeBitSlice_lt_two_pow hv (writeBitSlice_lt_two_pow hq hwf.mem_fits q) v addr⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
