/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.Params
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.Result
import CslibFrontier.Computability.WordRAM.Realization.SubSatProg
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large-Epoch Word-Fit Bounds and Hashing `RealizesBounded` Primitives

This module is an **intermediate building block toward `#3167` and `#5356`**, providing parameter
word-fit bounds and frontier-bounded Word-RAM hashing primitives for a single large hashed epoch
(`whpThreshold c ≤ N`, `Fits w N`) of the deamortized worst-case high-probability resizable
succinct dictionary; full dynamic epoch operations and deamortized migration remain open under
`#3167` and `#5356`.

All definitions and theorems in this module are **original** Word-RAM layout and `Memory.Prog`
adaptations, motivated by [Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA 2024,
Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024] and [Thorup, FOCS 2013][Thorup2013].

Specifically, this module defines:
1. `w`-bit word-fit bounds on all 13 packed-array table entry counts, all 7 layout entry
   bit-widths, and `Nat.log 2 N < w` for the per-epoch metadata budget `epochMetaWordsWhp`, via
   `largeEpoch_param_bounds` (reusing `SuccinctWhp.sixteen_mul_numBuckets_le_n_max`,
   `SuccinctWhp.totalBTreeNodesWhp_le_n_max`, `SuccinctBucket.globalPtrBits_le_of_lt_pow`, and
   `ResizableSuccinctWhp.pageSizeWhp_sq_le`).
2. A compact 9-word `word_enc_structure`-encoded `FeistelHashLayout` record together with
   frontier-bounded (`RealizesBounded .exact`, `¬ReadsWidth`) `Memory.Prog` evaluators:
   - `evalSaltedBoundedProg` directly reuses `BitPackedDoubleTabulation.evalGenProg` and its
     frontier-bounded certificate `BitPackedDoubleTabulation.realizesBounded_evalGen` (executing
     both Stage-1 odd-multiplier universe reduction and Stage-2 salted bit-packed double tabulation)
     by materializing `BitPackedDoubleTabulation.HashParams` on the fly at `0` memory cost from
     the 9-word `FeistelHashLayout` (distinct from the fixed-memory unbounded `Realizes .exact`
     `SuccinctWhp.feistelSplitRtProg` over a precomputed 38-word `SuccinctWhp.HashRt`), with
     unconditional exact memory cost `1 + 2 * L.dTab * (L.cTab + 2)`
     (`memoryCost_evalSaltedBoundedProg`) and a minimal read-only `Memory.FramedTriple`
     specification (`evalSaltedBoundedProg_framedTriple`, requiring no machine word-fit or
     `Fits L.w s.frontier` assumptions).
   - `feistelSplitBoundedProg` and `feistelReconBoundedProg` compose `evalSaltedBoundedProg` with
     one-round Feistel masking and XOR (targeting `BitPackedDoubleTabulation.evalSaltedZero`, shared
     with `SuccinctWhp.bktHash`), each with minimal read-only `Memory.FramedTriple` cost bound
     `≤ 1 + 2 * L.dTab * (L.cTab + 2)`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FeistelHashLayout`,
  `encFeistelHashLayout`: 9-word hash-table layout record and faithful register encoding.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.evalSaltedBoundedProg`,
  `EvalSaltedBoundedPre`, `feistelSplitBoundedProg`, `FeistelSplitPre`,
  `feistelReconBoundedProg`, `FeistelReconPre`: parameter-free `Memory.Prog` hashing and Feistel
  primitives built directly on `BitPackedDoubleTabulation.evalGenProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.largeEpoch_param_bounds`: `w`-bit
  word-fit bounds across all 13 packed-array table entry counts, all 7 layout entry bit-widths, and
  `Nat.log 2 N < w` for the large-epoch metadata layout.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.memoryCost_evalSaltedBoundedProg`,
  `realizesBounded_evalSaltedBounded`, `evalSaltedBoundedProg_framedTriple`,
  `realizesBounded_feistelSplit`, `feistelSplitBoundedProg_framedTriple`,
  `realizesBounded_feistelRecon`, `feistelReconBoundedProg_framedTriple`: exact memory cost,
  frontier-bounded `RealizesBounded .exact` certificates, and read-only `Memory.FramedTriple`
  specifications.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024]
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation, and High
  Independence*][Thorup2013]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
open Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Large-Epoch Metadata Word-Fit Bounds -/

private theorem largeEpoch_bucket_bounds {c N : ℕ} (hth : whpThreshold c ≤ N)
    (hN_1024 : 1024 ≤ N) :
    64 ≤ slabSize N ∧
    numBucketsWhp N * maxSlabsPerBktWhp N ≤ N ∧
    8 * numBucketsWhp N * slabSize N ≤ N ∧
    16 * maxTailWhp N ≤ N := by
  have hslab := (slabSize_eq_sq_of_pos (bucketBits_pos_of_whpThreshold hth)).1
  have hK64 : 64 ≤ slabSize N := by
    have h8 : 8 ≤ Nat.log 2 N := (by decide : 8 ≤ 6553600).trans
      ((le_bMinWhp c).trans (bMinWhp_le_log hth))
    have hell3 : 3 ≤ Dynamic.logLogFactor N :=
      (by decide : 3 ≤ Nat.clog 2 8).trans <|
        Nat.clog_mono_right 2 ((h8.trans (Nat.log_mono_right (le_max_left N 4))).trans
          (Nat.log_le_clog 2 _))
    have hL8 : 8 ≤ slabScale N :=
      (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hell3)
    nlinarith
  have hM_L12 := numBucketsWhp_mul_scale_pow12_le hth
  have hML2 : numBucketsWhp N * slabScale N ^ 2 ≤ N / 1024 :=
    Nat.le_div_iff_mul_le (by decide : 0 < 1024) |>.mpr <| by
      have h1024 : 1024 ≤ slabScale N ^ 10 :=
        (by decide : 1024 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left (two_le_slabScale N) 10)
      calc numBucketsWhp N * slabScale N ^ 2 * 1024
          ≤ numBucketsWhp N * slabScale N ^ 2 * slabScale N ^ 10 := Nat.mul_le_mul_left _ h1024
        _ = numBucketsWhp N * slabScale N ^ 12 := by ring
        _ ≤ N := hM_L12
  have hslabBkt : numBucketsWhp N * maxSlabsPerBktWhp N ≤ N := by
    have h4 : 4 ≤ slabScale N ^ 2 :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (two_le_slabScale N) 2)
    calc numBucketsWhp N * maxSlabsPerBktWhp N
        = numBucketsWhp N * (4 * slabScale N ^ 10) := rfl
      _ ≤ numBucketsWhp N * (slabScale N ^ 2 * slabScale N ^ 10) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
      _ = numBucketsWhp N * slabScale N ^ 12 := by ring
      _ ≤ N := hM_L12
  refine ⟨hK64, hslabBkt, ?_, ?_⟩
  · rw [hslab, Nat.mul_assoc]
    omega
  · unfold maxTailWhp
    rw [hslab]
    omega

/-- All 13 packed-array table entry counts, all 7 layout entry bit-widths, and `Nat.log 2 N < w`
for the large-epoch metadata budget `epochMetaWordsWhp` fit strictly inside `w`-bit words
(`≤ N < 2 ^ w`) whenever `whpThreshold c ≤ N` and `Fits w N`. -/
theorem largeEpoch_param_bounds {c w N : ℕ} (hth : whpThreshold c ≤ N) (hN : Fits w N) :
    globalPtrBits N ≤ w ∧
    Nat.log 2 N < w ∧
    bCharWhp N < w ∧
    bWhp N < w ∧
    fpBitsWhp N < w ∧
    nodeMetaBitsWhp N < w ∧
    keysWordBitsWhp N < w ∧
    valsWordBitsWhp N < w ∧
    BitPackedDoubleTabulation.topEntries (cTabWhp c) (dTabWhp c) (bCharWhp N) ≤ N ∧
    BitPackedDoubleTabulation.botEntries (dTabWhp c) (bCharWhp N) ≤ N ∧
    16 * numBucketsWhp N ≤ N ∧
    numBucketsWhp N * maxSlabsPerBktWhp N ≤ N ∧
    8 * numBucketsWhp N * slabSize N ≤ N ∧
    4 * (N / slabSize N + 4) ≤ N ∧
    16 * maxTailWhp N ≤ N ∧
    totalBTreeNodesWhp N ≤ N ∧
    maxTrieNodesWhp c N * 2 ^ bCharWhp N ≤ N ∧
    6 * maxTrieNodesWhp c N ≤ N ∧
    6 * qEpochWhp N + 6 ≤ N ∧
    4 * (N / pageSizeWhp N + 4) ≤ N ∧
    16 * pageSizeWhp N ≤ N := by
  have hN_pos : 0 < N := (whpThreshold_pos c).trans_le hth
  have hptr_pos : 0 < globalPtrBits N := Nat.clog_pos Nat.one_lt_two (by omega)
  have hptr_w : globalPtrBits N ≤ w := globalPtrBits_le_of_lt_pow le_rfl hN
  have hlog_w : Nat.log 2 N < w := Nat.log_lt_of_lt_pow hN_pos.ne' hN
  have hlog_ell := log_ge_mul_ell hth
  have hell := Dynamic.one_le_logLogFactor N
  have hkl_log := keysWordBitsWhp_lt_log hth
  have hvl_log := valsWordBitsWhp_lt_log hth
  obtain ⟨htb1, htb2, _, htc, htm, htl⟩ := sublinear_table_bits_le hth
  have hN_1024 : 1024 ≤ N := (by decide : 1024 ≤ 2 ^ 10).trans <|
    (Nat.pow_le_pow_right (by decide) (by omega : 10 ≤ Nat.log 2 N)).trans
      (Nat.pow_log_le_self 2 hN_pos.ne')
  obtain ⟨hK64, hslabBkt, h8MK, h16tail⟩ := largeEpoch_bucket_bounds hth hN_1024
  have h16pg_le : 16 * pageSizeWhp N ≤ N := by
    nlinarith [pageSizeWhp_sq_le hth, le_max_left 32 (Nat.clog 2 (N + 2))]
  have hdiv4 : ∀ k, 32 ≤ k → 4 * (N / k + 4) ≤ N := fun k hk => by
    have := Nat.div_le_div_left (a := N) hk (by decide : 0 < 32)
    have := Nat.div_mul_le_self N 32
    omega
  have hbc_pos : 0 < bCharWhp N := by
    unfold bCharWhp
    omega
  have hbw_pos : 0 < bWhp N := by
    unfold bWhp
    omega
  refine ⟨hptr_w, hlog_w, ?_, ?_, ?_, ?_, by omega, by omega,
    (Nat.le_mul_of_pos_right _ hbc_pos).trans htb1,
    (Nat.le_mul_of_pos_right _ hbw_pos).trans htb2,
    sixteen_mul_numBuckets_le_n_max hth, hslabBkt, h8MK, hdiv4 _ (by omega), h16tail,
    totalBTreeNodesWhp_le_n_max hth,
    (Nat.le_mul_of_pos_right _ hptr_pos).trans htc,
    (Nat.le_mul_of_pos_right _ hptr_pos).trans htm,
    (Nat.le_mul_of_pos_right _ hptr_pos).trans htl,
    hdiv4 _ (le_max_left 32 _), h16pg_le⟩
  · unfold bCharWhp
    omega
  · unfold bWhp
    omega
  · unfold fpBitsWhp
    omega
  · unfold nodeMetaBitsWhp
    omega

/-! ## Section 2: `FeistelHashLayout` and Frontier-Bounded Hash / Feistel Evaluators -/

/-- Compact 9-word runtime layout of a `BitPackedDoubleTabulation` + one-round Feistel hash table
stored in memory starting at `hashBase`. -/
structure FeistelHashLayout where
  /-- Base word address of the hash seed (`mem hashBase = α`, top table at `hashBase + 1`). -/
  hashBase : ℕ
  /-- Word offset of the bottom table (`BitPackedDoubleTabulation.offBot w cTab dTab bChar`). -/
  offBot : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Stage-1 input key bit-width `w₀` (`0 < w₀ ≤ w`). -/
  w₀ : ℕ
  /-- Stage-1 reduced key bit-width `rBits`. -/
  rBits : ℕ
  /-- Number of data characters `cTab` in Stage-2 double tabulation. -/
  cTab : ℕ
  /-- Number of outer output copies `dTab` in Stage-2 double tabulation. -/
  dTab : ℕ
  /-- Character bit-width `bChar` (`< w`). -/
  bChar : ℕ
  /-- Output bit-width `bBits` (`≤ w`, or `< w` for Feistel split/reconstruct). -/
  bBits : ℕ

/-- Faithful 9-word register encoding of `FeistelHashLayout`: slot 0 `hashBase`, slot 1 `offBot`,
slot 2 `w`, slot 3 `w₀`, slot 4 `rBits`, slot 5 `cTab`, slot 6 `dTab`, slot 7 `bChar`,
slot 8 `bBits`. -/
word_enc_structure encFeistelHashLayout : FeistelHashLayout where
  hashBase : wordWords, offBot : wordWords, w : wordWords, w₀ : wordWords,
  rBits : wordWords, cTab : wordWords, dTab : wordWords, bChar : wordWords, bBits : wordWords

instance : WordEncoding FeistelHashLayout := ⟨9, encFeistelHashLayout⟩

private structure HashParamsRec where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Shift count `w₀ - rBits`. -/
  shiftR : ℕ
  /-- Half-chunk bit-width `⌊(w₀ - 1) / 2⌋`. -/
  halfM : ℕ
  /-- Double half-chunk bit-width `2 * ⌊(w₀ - 1) / 2⌋`. -/
  twoHalfM : ℕ
  /-- Low `(w₀ - 1)`-bit mask `2 ^ (w₀ - 1) - 1`. -/
  maskM : ℕ
  /-- Half-chunk mask `2 ^ halfM - 1`. -/
  maskHalf : ℕ
  /-- Upper-half remainder mask `2 ^ ((w₀ - 1) - halfM) - 1`. -/
  maskRem : ℕ
  /-- Top odd-bit mask `2 ^ ((w₀ - 1) - twoHalfM) - 1`. -/
  maskTop : ℕ
  /-- Character bit-width `bChar`. -/
  bChar : ℕ
  /-- Character mask `2 ^ bChar - 1`. -/
  maskB : ℕ
  /-- Character radix `2 ^ bChar`. -/
  powB : ℕ
  /-- Output bit-width `bBits`. -/
  mOut : ℕ
  /-- Bottom-table word offset `offBot`. -/
  offBot : ℕ
  /-- Chunk count plus one `cTab + 1`. -/
  cPlusOne : ℕ
  /-- Chunk count `cTab`. -/
  cTab : ℕ
  /-- Outer dimension `dTab`. -/
  dTab : ℕ

private word_enc_structure encHashParamsRec : HashParamsRec where
  w : wordWords, shiftR : wordWords, halfM : wordWords, twoHalfM : wordWords,
  maskM : wordWords, maskHalf : wordWords, maskRem : wordWords, maskTop : wordWords,
  bChar : wordWords, maskB : wordWords, powB : wordWords, mOut : wordWords,
  offBot : wordWords, cPlusOne : wordWords, cTab : wordWords, dTab : wordWords

private instance : WordEncoding HashParamsRec := ⟨16, encHashParamsRec⟩

private def mkHashParamsRecProg : FeistelHashLayout → Memory.Prog HashParamsRec
  | L => do
    let shiftR ← subSatProg (L.w₀, L.rBits)
    let m ← pure (L.w₀ - 1)
    let halfM ← pure (m >>> 1)
    let twoHalfM ← pure (halfM + halfM)
    let maskM ← pure ((1 <<< m) - 1)
    let maskHalf ← pure ((1 <<< halfM) - 1)
    let maskRem ← pure ((1 <<< (m - halfM)) - 1)
    let maskTop ← pure ((1 <<< (m - twoHalfM)) - 1)
    let powB ← pure (1 <<< L.bChar)
    let maskB ← pure (powB - 1)
    let cPlusOne ← pure (L.cTab + 1)
    pure ⟨L.w, shiftR, halfM, twoHalfM, maskM, maskHalf, maskRem, maskTop,
      L.bChar, maskB, powB, L.bBits, L.offBot, cPlusOne, L.cTab, L.dTab⟩

private def MkHashParamsPre (w : ℕ) : FeistelHashLayout → Memory.State → Prop
  | L, _s => w = L.w ∧ 0 < L.w₀ ∧ L.w₀ ≤ w ∧ L.bChar < w ∧ L.cTab + 1 < 2 ^ w

private theorem realizesBounded_mkHashParamsRec :
    RealizesBounded .exact mkHashParamsRecProg
      (WordEncoding.encode (α := FeistelHashLayout))
      (WordEncoding.encode (α := HashParamsRec))
      MkHashParamsPre (fun _ _ => 0) := by
  have hss := realizesBounded_subSat
  realize
  all_goals (
    obtain ⟨rfl, hw₀, hw₀_le, hbc, hc1⟩ := h
    have hw : 0 < d.w := lt_of_lt_of_le hw₀ hw₀_le
    dsimp only [Fits] at *
    try simp only [Nat.shiftLeft_eq 1, one_mul, Nat.shiftRight_eq_div_pow _ 1, pow_one] at *
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have hmul2 : 2 * ((d.w₀ - 1) / 2) ≤ d.w₀ - 1 := Nat.mul_div_le _ 2)
  all_goals first
    | exact Nat.one_lt_two_pow hw.ne'
    | exact Nat.one_le_two_pow
    | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    | exact hc1
    | omega

private def toHashParams (r : HashParamsRec) : BitPackedDoubleTabulation.HashParams :=
  encHashParamsRec r

private def mkHashParamsProg : FeistelHashLayout → Memory.Prog BitPackedDoubleTabulation.HashParams
  | L => do
    let r ← mkHashParamsRecProg L
    pure (toHashParams r)

private theorem clientState_mkHashParamsProg (L : FeistelHashLayout) (s : Memory.State) :
    (Memory.spec 0).clientState s (mkHashParamsProg L) = s := by
  unfold mkHashParamsProg mkHashParamsRecProg
  simp only [pure_bind, bind_assoc]
  rw [StateTransitionSpec.clientState_bind, clientState_subSatProg,
    StateTransitionSpec.clientState_pure]

private theorem memoryCost_mkHashParamsProg (L : FeistelHashLayout) (s : Memory.State) :
    memoryCost (mkHashParamsProg L) s = 0 := by
  unfold mkHashParamsProg mkHashParamsRecProg
  simp only [pure_bind, bind_assoc, Realization.memoryCost_bind', memoryCost_subSatProg,
    memoryCost_pure]

private theorem validHistory_mkHashParamsRecProg (w : ℕ) (L : FeistelHashLayout)
    (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mkHashParamsRecProg L)) := by
  unfold mkHashParamsRecProg
  simp only [pure_bind]
  exact validHistory_bind_step (validHistory_subSatProg (w := w) (L.w₀, L.rBits) s) <| by
    rw [clientState_subSatProg]
    exact trivial

private theorem validHistory_mkHashParamsProg (w : ℕ) (L : FeistelHashLayout) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mkHashParamsProg L)) :=
  validHistory_bind_step (validHistory_mkHashParamsRecProg w L s) (validHistory_pure ..)

private theorem clientResult_mkHashParamsProg {L : FeistelHashLayout} (s : Memory.State)
    (hoff : L.offBot = BitPackedDoubleTabulation.offBot L.w L.cTab L.dTab L.bChar) :
    (Memory.spec 0).clientResult s (mkHashParamsProg L) =
      BitPackedDoubleTabulation.mkHashParams L.w L.w₀ L.rBits L.cTab L.dTab L.bChar L.bBits := by
  unfold mkHashParamsProg mkHashParamsRecProg
  simp only [pure_bind, bind_assoc, StateTransitionSpec.clientResult_bind, clientResult_subSatProg,
    StateTransitionSpec.clientResult_pure, Nat.shiftRight_eq_div_pow _ 1, pow_one]
  funext i
  fin_cases i <;>
    simp [toHashParams, BitPackedDoubleTabulation.mkHashParams, hoff, Nat.shiftLeft_eq 1, two_mul]

private theorem realizesBounded_mkHashParams :
    RealizesBounded .exact mkHashParamsProg
      (WordEncoding.encode (α := FeistelHashLayout))
      (WordEncoding.encode (α := BitPackedDoubleTabulation.HashParams))
      MkHashParamsPre (fun _ _ => 0) :=
  realizesBounded_mkHashParamsRec.result (fun _ => toHashParams) fun _ _ => rfl

/-- Frontier-bounded salted bit-packed double-tabulation evaluation (`RealizesBounded .exact`,
`¬ReadsWidth`): materializes `BitPackedDoubleTabulation.HashParams` from the compact 9-word
`FeistelHashLayout` at `0` memory cost and invokes `BitPackedDoubleTabulation.evalGenProg`
(running both Stage-1 odd-multiplier reduction and Stage-2 salted double tabulation in
`1 + 2 * L.dTab * (L.cTab + 2)` memory reads). -/
def evalSaltedBoundedProg : FeistelHashLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (sVal, uVal)) => do
    let hp ← mkHashParamsProg L
    BitPackedDoubleTabulation.evalGenProg (hp, ((L.hashBase, sVal), uVal))

/-- Exact `memoryCost` of `evalSaltedBoundedProg`: `1 + 2 * L.dTab * (L.cTab + 2)`,
unconditionally independent of `L.offBot`. -/
theorem memoryCost_evalSaltedBoundedProg (L : FeistelHashLayout) (sVal uVal : ℕ)
    (s : Memory.State) :
    memoryCost (evalSaltedBoundedProg (L, (sVal, uVal))) s = 1 + 2 * L.dTab * (L.cTab + 2) := by
  unfold evalSaltedBoundedProg
  rw [Realization.memoryCost_bind', memoryCost_mkHashParamsProg, clientState_mkHashParamsProg,
    Nat.zero_add, BitPackedDoubleTabulation.memoryCost_evalGenProg]
  unfold mkHashParamsProg mkHashParamsRecProg
  simp only [pure_bind, bind_assoc, StateTransitionSpec.clientResult_bind, clientResult_subSatProg,
    BitPackedDoubleTabulation.hpD, BitPackedDoubleTabulation.hpCTab, toHashParams]
  rfl

/-- Precondition for `evalSaltedBoundedProg`. -/
@[expose] def EvalSaltedBoundedPre (w : ℕ) : FeistelHashLayout × (ℕ × ℕ) → Memory.State → Prop
  | (L, (sVal, uVal)), s =>
    w = L.w ∧ 0 < L.w₀ ∧ L.w₀ ≤ w ∧ L.bChar < w ∧ L.bBits ≤ w ∧
    L.offBot = BitPackedDoubleTabulation.offBot L.w L.cTab L.dTab L.bChar ∧
    s.mem L.hashBase < 2 ^ (L.w₀ - 1) ∧ sVal < 2 ^ L.bChar ∧ uVal < 2 ^ L.w₀ ∧
    L.cTab + 1 < 2 ^ w ∧
    BitPackedDoubleTabulation.topEntries L.cTab L.dTab L.bChar < 2 ^ w ∧
    Fits w (L.hashBase + BitPackedDoubleTabulation.space L.w L.cTab L.dTab L.bChar L.bBits)

private theorem evalGenPre_of_evalSalted {w sVal uVal : ℕ} {L : FeistelHashLayout}
    {s : Memory.State} (hpre : EvalSaltedBoundedPre w (L, (sVal, uVal)) s) :
    BitPackedDoubleTabulation.EvalGenPre w
      (BitPackedDoubleTabulation.mkHashParams L.w L.w₀ L.rBits L.cTab L.dTab L.bChar L.bBits,
        ((L.hashBase, sVal), uVal)) s := by
  obtain ⟨rfl, hw₀, hw₀_le, hbc, hM, _, hα, hs_lt, hu_lt, hc1, htop_lt, hfit_sp⟩ := hpre
  have hw : 0 < L.w := lt_of_lt_of_le hw₀ hw₀_le
  have hbot_lt : BitPackedDoubleTabulation.botEntries L.dTab L.bChar < 2 ^ L.w :=
    (show L.dTab * 2 ^ L.bChar ≤ (L.cTab + 1) * L.dTab * 2 ^ L.bChar by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt htop_lt
  have hd_lt : L.dTab < 2 ^ L.w :=
    (Nat.le_mul_of_pos_right L.dTab (Nat.two_pow_pos L.bChar)).trans_lt hbot_lt
  have h2pow : 2 * 2 ^ (L.w₀ - 1) = 2 ^ L.w₀ := by rw [← pow_succ', Nat.sub_add_cancel hw₀]
  have h1 : 1 ≤ 2 ^ (L.w₀ - 1) := Nat.one_le_two_pow
  refine ⟨⟨L.w₀, L.rBits, L.cTab, L.dTab, L.bChar, L.bBits, hw, hw₀, hw₀_le, hbc, hM,
    htop_lt, hbot_lt, hc1, hd_lt, hfit_sp, rfl⟩, ?_, ?_, ?_⟩
  · simp only [BitPackedDoubleTabulation.hpMaskM_mk]
    omega
  · simpa only [BitPackedDoubleTabulation.hpPowB_mk] using hs_lt
  · simp only [BitPackedDoubleTabulation.hpMaskM_mk, Nat.shiftLeft_eq, pow_one]
    omega

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for
`evalSaltedBoundedProg`, composing `mkHashParamsProg` with
`BitPackedDoubleTabulation.realizesBounded_evalGen`. -/
theorem realizesBounded_evalSaltedBounded :
    RealizesBounded .exact evalSaltedBoundedProg
      (WordEncoding.encode (α := FeistelHashLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      EvalSaltedBoundedPre (fun _ _ => 0) := by
  have hP := realizesBounded_mkHashParams.reindex
    (fun (d : FeistelHashLayout × (ℕ × ℕ)) => d.1)
    (WordEncoding.encode (α := FeistelHashLayout × (ℕ × ℕ)))
    (Fin.castAdd 2) fun ⟨_, _, _⟩ i => by
      fin_cases i <;> rfl
  let ix : Fin 19 → Fin 27 := fun i =>
    if h : i.val < 16 then ⟨11 + i.val, by omega⟩
    else if i.val = 16 then ⟨0, by omega⟩
    else if i.val = 17 then ⟨9, by omega⟩
    else ⟨10, by omega⟩
  have hQ := BitPackedDoubleTabulation.realizesBounded_evalGen.reindex
    (fun (x : (FeistelHashLayout × (ℕ × ℕ)) × BitPackedDoubleTabulation.HashParams) =>
      (x.2, ((x.1.1.hashBase, x.1.2.1), x.1.2.2)))
    (((WordEncoding.encode (α := FeistelHashLayout × (ℕ × ℕ))).prodMap
      (WordEncoding.encode (α := BitPackedDoubleTabulation.HashParams))).trans
        (Fin.appendEquiv _ _).toEmbedding)
    ix fun ⟨⟨_, _, _⟩, _⟩ i => by
      fin_cases i <;> rfl
  refine ((hP.bind₀ hQ).congr fun ⟨_, _, _⟩ => rfl).consequence ?_ (fun _ _ => le_rfl)
  rintro w ⟨L, sVal, uVal⟩ s _ _ hpre
  have ⟨hwEq, hw₀, hw₀_le, hbc, _, hoff, _, _, _, hc1, _, _⟩ := hpre
  subst hwEq
  refine ⟨⟨rfl, hw₀, hw₀_le, hbc, hc1⟩, ?_⟩
  rw [clientState_mkHashParamsProg, clientResult_mkHashParamsProg s hoff]
  exact evalGenPre_of_evalSalted hpre

/-- Read-only `Memory.FramedTriple` specification for `evalSaltedBoundedProg` (`S = ∅`, unchanged
state), cost bound `≤ 1 + 2 * L.dTab * (L.cTab + 2)`, returning
`(BitPackedDoubleTabulation.evalSalted ... θ (salt, u)).val` under only the minimal read-only
hypotheses (`0 < L.w`, `0 < L.w₀`, `s_max ≤ 2 ^ L.bChar`, `L.offBot = offBot ...`, `SeedRep`, and
`L.hashBase + space ≤ s.frontier`). -/
theorem evalSaltedBoundedProg_framedTriple {U s_max : ℕ} {L : FeistelHashLayout}
    {θ : BitPackedDoubleTabulation.Seed L.w₀ L.cTab L.dTab L.bChar L.bBits} {s : Memory.State}
    (hw : 0 < L.w) (hw₀ : 0 < L.w₀) (hs_max : s_max ≤ 2 ^ L.bChar)
    (hoff : L.offBot = BitPackedDoubleTabulation.offBot L.w L.cTab L.dTab L.bChar)
    (hrep : BitPackedDoubleTabulation.SeedRep L.hashBase L.w L.w₀ L.cTab L.dTab L.bChar
      L.bBits θ s.mem)
    (hfr : L.hashBase + BitPackedDoubleTabulation.space L.w L.cTab L.dTab L.bChar L.bBits ≤
      s.frontier)
    (salt : Fin s_max) (u : Fin U) :
    Memory.FramedTriple L.w s (evalSaltedBoundedProg (L, (salt.val, u.val)))
      (1 + 2 * L.dTab * (L.cTab + 2)) ∅ fun r t =>
        r = (BitPackedDoubleTabulation.evalSalted U L.w₀ L.rBits L.cTab L.dTab L.bChar
          L.bBits s_max θ (salt, u)).val ∧ t = s := by
  obtain ⟨hres_ev, hst_ev⟩ := BitPackedDoubleTabulation.evalProg_spec (R := L.rBits)
    hw₀ hs_max hrep salt u
  have hvh : (Memory.spec L.w).ValidHistory s
      ((Memory.spec L.w).clientHistory s (evalSaltedBoundedProg (L, (salt.val, u.val)))) := by
    unfold evalSaltedBoundedProg
    refine validHistory_bind_step (validHistory_mkHashParamsProg L.w L s) ?_
    rw [clientState_mkHashParamsProg, clientResult_mkHashParamsProg s hoff]
    exact BitPackedDoubleTabulation.validHistory_evalGenProg rfl hw
      (salt.isLt.trans_le hs_max) hfr
  have hst : (Memory.spec 0).clientState s (evalSaltedBoundedProg (L, (salt.val, u.val))) = s := by
    unfold evalSaltedBoundedProg
    rw [StateTransitionSpec.clientState_bind, clientState_mkHashParamsProg,
      clientResult_mkHashParamsProg s hoff]
    exact hst_ev
  have hres : (Memory.spec 0).clientResult s (evalSaltedBoundedProg (L, (salt.val, u.val))) =
      (BitPackedDoubleTabulation.evalSalted U L.w₀ L.rBits L.cTab L.dTab L.bChar L.bBits s_max θ
        (salt, u)).val := by
    unfold evalSaltedBoundedProg
    rw [StateTransitionSpec.clientResult_bind, clientState_mkHashParamsProg,
      clientResult_mkHashParamsProg s hoff]
    exact hres_ev
  exact Memory.FramedTriple.of_readOnly hvh hst hres
    (memoryCost_evalSaltedBoundedProg L salt.val u.val s).le

/-- Split key `uVal` into `(feistelBucket, keyQuotient)` in `Memory.Prog`
(`RealizesBounded .exact`, `¬ReadsWidth`). -/
def feistelSplitBoundedProg : FeistelHashLayout × ℕ → Memory.Prog (ℕ × ℕ)
  | (L, uVal) => do
    let powBkt ← pure (1 <<< L.bBits)
    let maskBkt ← pure (powBkt - 1)
    let qU ← pure (uVal >>> L.bBits)
    let lowU ← pure (uVal &&& maskBkt)
    let z0 ← pure 0
    let hQ ← evalSaltedBoundedProg (L, (z0, qU))
    let bkt ← pure ((hQ &&& maskBkt) ^^^ lowU)
    pure (bkt, qU)

/-- Precondition for `feistelSplitBoundedProg`. -/
@[expose] def FeistelSplitPre (w : ℕ) : FeistelHashLayout × ℕ → Memory.State → Prop
  | (L, uVal), s =>
    L.bBits < w ∧ EvalSaltedBoundedPre w (L, (0, uVal >>> L.bBits)) s

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for
`feistelSplitBoundedProg`. -/
theorem realizesBounded_feistelSplit :
    RealizesBounded .exact feistelSplitBoundedProg
      (WordEncoding.encode (α := FeistelHashLayout × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      FeistelSplitPre (fun _ _ => 0) := by
  have hes := realizesBounded_evalSaltedBounded
  realize
  all_goals (
    rcases d with ⟨L, uVal⟩
    obtain ⟨hbb, hpre⟩ := h
    have hwVal : w = L.w := hpre.1
    subst hwVal
    dsimp only at *
    try simp only [Nat.shiftLeft_eq 1, one_mul] at *
    have hpow_b : 2 ^ L.bBits < 2 ^ L.w := Nat.pow_lt_pow_right Nat.one_lt_two hbb)
  all_goals try exact Nat.one_le_two_pow
  all_goals try exact hpow_b
  all_goals try exact hpre
  exact (Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt ..)
    (Nat.and_two_pow_sub_one_lt ..)).trans hpow_b

/-- Read-only `Memory.FramedTriple` specification for `feistelSplitBoundedProg` (`S = ∅`, unchanged
state), cost bound `≤ 1 + 2 * L.dTab * (L.cTab + 2)`, returning
`(feistelBucket L.bBits (evalSaltedZero ... θ) u.val, keyQuotient L.bBits u.val)`. -/
theorem feistelSplitBoundedProg_framedTriple {U : ℕ} {L : FeistelHashLayout}
    {θ : BitPackedDoubleTabulation.Seed L.w₀ L.cTab L.dTab L.bChar L.bBits}
    {s : Memory.State} (hw : 0 < L.w) (hw₀ : 0 < L.w₀)
    (hoff : L.offBot = BitPackedDoubleTabulation.offBot L.w L.cTab L.dTab L.bChar)
    (hrep : BitPackedDoubleTabulation.SeedRep L.hashBase L.w L.w₀ L.cTab L.dTab L.bChar
      L.bBits θ s.mem)
    (hfr : L.hashBase + BitPackedDoubleTabulation.space L.w L.cTab L.dTab L.bChar L.bBits ≤
      s.frontier)
    (u : Fin U) :
    Memory.FramedTriple L.w s (feistelSplitBoundedProg (L, u.val))
      (1 + 2 * L.dTab * (L.cTab + 2)) ∅ fun r t =>
        r = (feistelBucket L.bBits
            (BitPackedDoubleTabulation.evalSaltedZero U L.w₀ L.rBits L.cTab L.dTab L.bChar
              L.bBits θ) u.val,
          keyQuotient L.bBits u.val) ∧ t = s := by
  have hq_lt : keyQuotient L.bBits u.val < U := (Nat.div_le_self u.val _).trans_lt u.isLt
  have hq_eq : u.val >>> L.bBits = keyQuotient L.bBits u.val :=
    Nat.shiftRight_eq_div_pow u.val L.bBits
  have hev := evalSaltedBoundedProg_framedTriple (U := U) (s_max := 1) hw hw₀ Nat.one_le_two_pow
    hoff hrep hfr ⟨0, Nat.zero_lt_one⟩ ⟨keyQuotient L.bBits u.val, hq_lt⟩
  dsimp only at hev
  unfold feistelSplitBoundedProg
  framed_triple [pure_bind, hq_eq]
  refine ⟨Prod.ext ?_ rfl, rfl⟩
  simp only [feistelBucket, BitPackedDoubleTabulation.evalSaltedZero, dite_eq_left hq_lt, keyLow,
    Nat.shiftLeft_eq 1, one_mul, Nat.and_two_pow_sub_one_eq_mod]

/-- Reconstruct key `feistelReconstruct L.bBits (evalSaltedZero ... θ) bkt qVal` in `Memory.Prog`
(`RealizesBounded .exact`, `¬ReadsWidth`). -/
def feistelReconBoundedProg : FeistelHashLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (bkt, qVal)) => do
    let powBkt ← pure (1 <<< L.bBits)
    let maskBkt ← pure (powBkt - 1)
    let z0 ← pure 0
    let hQ ← evalSaltedBoundedProg (L, (z0, qVal))
    let lowU ← pure ((hQ &&& maskBkt) ^^^ (bkt &&& maskBkt))
    pure ((qVal <<< L.bBits) + lowU)

/-- Precondition for `feistelReconBoundedProg`. -/
@[expose] def FeistelReconPre (w : ℕ) : FeistelHashLayout × (ℕ × ℕ) → Memory.State → Prop
  | (L, (_bkt, qVal)), s =>
    L.bBits < w ∧ qVal < 2 ^ (w - L.bBits) ∧ EvalSaltedBoundedPre w (L, (0, qVal)) s

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for
`feistelReconBoundedProg`. -/
theorem realizesBounded_feistelRecon :
    RealizesBounded .exact feistelReconBoundedProg
      (WordEncoding.encode (α := FeistelHashLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      FeistelReconPre (fun _ _ => 0) := by
  have hes := realizesBounded_evalSaltedBounded
  realize
  all_goals (
    rcases d with ⟨L, ⟨bkt, qVal⟩⟩
    obtain ⟨hbb, hq_lt, hpre⟩ := h
    have hwVal : w = L.w := hpre.1
    subst hwVal
    dsimp only at *
    try simp only [Nat.shiftLeft_eq 1, one_mul] at *
    have hpow_b : 2 ^ L.bBits < 2 ^ L.w := Nat.pow_lt_pow_right Nat.one_lt_two hbb
    have hpow_sum : 2 ^ (L.w - L.bBits) * 2 ^ L.bBits = 2 ^ L.w := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hbb.le]
    have hlow_lt : ∀ a b, (a &&& (2 ^ L.bBits - 1)) ^^^ (b &&& (2 ^ L.bBits - 1)) < 2 ^ L.bBits :=
      fun _ _ => Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt ..)
        (Nat.and_two_pow_sub_one_lt ..)
    have hsh_lt : qVal <<< L.bBits < 2 ^ L.w := by
      rw [Nat.shiftLeft_eq, ← hpow_sum]
      exact Nat.mul_lt_mul_of_pos_right hq_lt (Nat.two_pow_pos _))
  all_goals try exact Nat.one_le_two_pow
  all_goals try exact hpow_b
  all_goals try exact hpre
  all_goals try exact (hlow_lt _ _).trans hpow_b
  rw [Nat.shiftLeft_eq]
  calc qVal * 2 ^ L.bBits + (((Memory.spec 0).clientResult s
        (evalSaltedBoundedProg (L, (0, qVal))) &&& (2 ^ L.bBits - 1)) ^^^
        (bkt &&& (2 ^ L.bBits - 1)))
      < qVal * 2 ^ L.bBits + 2 ^ L.bBits := Nat.add_lt_add_left (hlow_lt _ _) _
    _ = (qVal + 1) * 2 ^ L.bBits := by ring
    _ ≤ 2 ^ (L.w - L.bBits) * 2 ^ L.bBits := Nat.mul_le_mul_right _ hq_lt
    _ = 2 ^ L.w := hpow_sum

/-- Read-only `Memory.FramedTriple` specification for `feistelReconBoundedProg` (`S = ∅`, unchanged
state), cost bound `≤ 1 + 2 * L.dTab * (L.cTab + 2)`, returning
`feistelReconstruct L.bBits (evalSaltedZero ... θ) bkt qVal`. -/
theorem feistelReconBoundedProg_framedTriple {U bkt qVal : ℕ} {L : FeistelHashLayout}
    {θ : BitPackedDoubleTabulation.Seed L.w₀ L.cTab L.dTab L.bChar L.bBits}
    {s : Memory.State} (hw : 0 < L.w) (hw₀ : 0 < L.w₀) (hq_lt : qVal < U)
    (hoff : L.offBot = BitPackedDoubleTabulation.offBot L.w L.cTab L.dTab L.bChar)
    (hrep : BitPackedDoubleTabulation.SeedRep L.hashBase L.w L.w₀ L.cTab L.dTab L.bChar
      L.bBits θ s.mem)
    (hfr : L.hashBase + BitPackedDoubleTabulation.space L.w L.cTab L.dTab L.bChar L.bBits ≤
      s.frontier) :
    Memory.FramedTriple L.w s (feistelReconBoundedProg (L, (bkt, qVal)))
      (1 + 2 * L.dTab * (L.cTab + 2)) ∅ fun r t =>
        r = feistelReconstruct L.bBits
            (BitPackedDoubleTabulation.evalSaltedZero U L.w₀ L.rBits L.cTab L.dTab L.bChar
              L.bBits θ) bkt qVal ∧ t = s := by
  have hev := evalSaltedBoundedProg_framedTriple (U := U) (s_max := 1) hw hw₀ Nat.one_le_two_pow
    hoff hrep hfr ⟨0, Nat.zero_lt_one⟩ ⟨qVal, hq_lt⟩
  dsimp only at hev
  unfold feistelReconBoundedProg
  framed_triple [pure_bind]
  refine ⟨?_, rfl⟩
  simp only [feistelReconstruct, BitPackedDoubleTabulation.evalSaltedZero, dite_eq_left hq_lt,
    Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
