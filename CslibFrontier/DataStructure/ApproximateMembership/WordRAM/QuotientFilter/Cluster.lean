/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.ApproximateMembership.WordRAM.QuotientFilter.SlotArray
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.Bitwise

/-!
# Memory-Program Realization of Quotient-Filter Cluster Operations

This module implements and certifies the deterministic cluster-level operations (`queryCluster`,
`insertCluster`, `deleteCluster`) of the Word-RAM quotient filter as a unified `Memory.Prog`
program `clusterOpProg`, certified for width-independent compilation via the `realize` tactic
(`realizes_clusterOp`). Word-RAM register assignment and machine-code assembly live in
`CslibFrontier/DataStructure/ApproximateMembership/WordRAM/QuotientFilter/Code.lean`.

## Main definitions

* `ClusterInput`, `ClusterInput.words`, `mkClusterInput`, `ClusterSafe`: 15-field runtime
  parameter record for cluster operations, its 15-word vector embedding for `WordEncoding`,
  concrete constructor, and word-width safety envelope.
* `ScanEnv`, `ScanEnv.equiv`, `ScanState`, `ScanState.equiv`, `ScanStepCtx`, `ScanStepCtx.equiv`,
  `scanStepTargetProg`, `scanStepQueryProg`: named records and step helpers for the cluster scan.
* `clusterOpProg`: unified deterministic `Memory.Prog` cluster operation
  (`0` = insert, `1` = delete, `2` = query).
* `SlotFrame`: memory-frame relation restricting modifications to the four bit-packed slot arrays
  `[fullBase base w w₀ n, base + space w w₀ n k)`.

## Main results

* `quotBits_lt_w_of_fits_space`: `quotBits w₀ n < w` holds whenever `0 < w₀`, `2 * w₀ ≤ w`, and
  `Fits w (base + space w w₀ n k)`.
* `clusterSafe_mkClusterInput`, `ClusterSafe.fits_encode`: `mkClusterInput` satisfies
  `ClusterSafe`, and every encoded word of a `ClusterSafe` input fits in `w` bits.
* `realizes_scanStepQuery`, `validHistory_scanStepQuery`, `memoryCost_scanStepQuery`:
  width-independent realization, memory admissibility, and zero memory cost for
  `scanStepQueryProg`.
* `realizes_clusterOp`, `validHistory_clusterOp_mk`, `memoryCost_clusterOp_mk_le`:
  width-independent `Realizes .exact` certificate, memory admissibility, and `11 * ℓ + 13`
  memory-operation bound for `clusterOpProg`.
* `clusterOpProg_mk_insert`, `clusterOpProg_mk_delete`, `clusterOpProg_mk_query`: pure
  `FilterState` refinement and `SlotFrame` specifications coupling `clusterOpProg` to
  `FilterInv.insertState`, `FilterInv.deleteState`, and `bucketRun` membership.
-/

public section

namespace Cslib.DataStructure.ApproximateMembership.QuotientFilter

open Finset
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.StateTransitionSpec
  (clientResult_bind clientState_bind clientResult_pure clientState_pure)
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.LinearProbing

-- Scope imported `simp` rules locally so they do not leak into downstream modules.
attribute [local simp] Cslib.WordRAM.Realization.memoryCost_bind'
attribute [local simp] Cslib.DataStructure.StateTransitionSpec.clientResult_pure

/-! ## Section 1: Cluster operation input record (`ClusterInput`) -/

/-- The 15-word runtime input record passed to the quotient-filter cluster program `clusterOpProg`.
The fields appear in register order `0..14` matching `ClusterInput.words`. -/
@[ext] structure ClusterInput where
  /-- Target quotient slot `q.val`. -/
  qVal : ℕ
  /-- Target remainder `r.val`. -/
  rVal : ℕ
  /-- Operation tag (`0` = insert, `1` = delete, `2` = query). -/
  opTag : ℕ
  /-- Slot capacity `2 ^ b` (`b = quotBits w₀ n`). -/
  slotCap : ℕ
  /-- Cyclic slot bitmask `2 ^ b - 1`. -/
  slotMask : ℕ
  /-- Base word address of the `isFull` bitmap. -/
  fullBase : ℕ
  /-- Base word address of the `isOcc` bitmap. -/
  occBase : ℕ
  /-- Base word address of the `isRunStart` bitmap. -/
  runBase : ℕ
  /-- Base word address of the `remAt` packed array. -/
  remBase : ℕ
  /-- Log₂ packing factor `slotPackShift b 1 w` for `1`-bit bitmaps. -/
  pBit : ℕ
  /-- Intra-word bit-index mask `2 ^ pBit - 1` for `1`-bit bitmaps. -/
  pBitMask : ℕ
  /-- Log₂ packing factor `slotPackShift b f w` for `f`-bit remainders. -/
  pRem : ℕ
  /-- Intra-word entry-index mask `2 ^ pRem - 1` for `f`-bit remainders. -/
  pRemMask : ℕ
  /-- Remainder bit-width `remBits w₀ k`. -/
  f : ℕ
  /-- Remainder value mask `2 ^ f - 1`. -/
  fMask : ℕ
deriving Repr, DecidableEq, Inhabited

/-- Faithful 15-word vector encoding of a `ClusterInput` in declaration order `0..14`. -/
@[expose] def ClusterInput.words : ClusterInput ↪ (Fin 15 → ℕ) where
  toFun d :=
    ![d.qVal, d.rVal, d.opTag, d.slotCap, d.slotMask,
      d.fullBase, d.occBase, d.runBase, d.remBase,
      d.pBit, d.pBitMask, d.pRem, d.pRemMask, d.f, d.fMask]
  inj' _ _ h := ClusterInput.ext
    (congrFun h 0) (congrFun h 1) (congrFun h 2) (congrFun h 3) (congrFun h 4)
    (congrFun h 5) (congrFun h 6) (congrFun h 7) (congrFun h 8) (congrFun h 9)
    (congrFun h 10) (congrFun h 11) (congrFun h 12) (congrFun h 13) (congrFun h 14)

instance : WordEncoding ClusterInput := ⟨15, ClusterInput.words⟩

/-- Construct the `ClusterInput` parameter record for `(base, w, w₀, n, k)` and `(q, r, opTag)`. -/
@[expose] def mkClusterInput (base w w₀ n k : ℕ)
    (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k)) (opTag : ℕ) : ClusterInput :=
  let b := quotBits w₀ n
  let f := remBits w₀ k
  let pBit := slotPackShift b 1 w
  let pRem := slotPackShift b f w
  { qVal := q.val
    rVal := r.val
    opTag := opTag
    slotCap := 2 ^ b
    slotMask := 2 ^ b - 1
    fullBase := fullBase base w w₀ n
    occBase := occBase base w w₀ n
    runBase := runBase base w w₀ n
    remBase := remBase base w w₀ n
    pBit := pBit
    pBitMask := 2 ^ pBit - 1
    pRem := pRem
    pRemMask := 2 ^ pRem - 1
    f := f
    fMask := 2 ^ f - 1 }

/-- Word-level safety envelope for `ClusterInput` at word width `w`. -/
structure ClusterSafe (w : ℕ) (d : ClusterInput) : Prop where
  one_lt_two_pow : 1 < 2 ^ w
  cap_pos : 0 < d.slotCap
  q_lt : d.qVal < d.slotCap
  r_le : d.rVal ≤ d.fMask
  op_lt : d.opTag < 4
  cap_ge_eight : 8 ≤ d.slotCap
  two_cap_le : 2 * d.slotCap ≤ 2 ^ w
  mask_lt : d.slotMask < d.slotCap
  full_lt : d.fullBase + (d.slotMask >>> d.pBit) < 2 ^ w
  occ_lt : d.occBase + (d.slotMask >>> d.pBit) < 2 ^ w
  run_lt : d.runBase + (d.slotMask >>> d.pBit) < 2 ^ w
  rem_lt : d.remBase + (d.slotMask >>> d.pRem) < 2 ^ w
  pBit_lt : d.pBit < w
  pBitMask_lt : d.pBitMask < w
  pRem_lt : d.pRem < w
  pRemMask_lt : d.pRemMask < 2 ^ w
  f_lt : d.f < w
  remPack_le : (d.pRemMask + 1) * d.f ≤ w
  fMask_lt_f : d.fMask < 2 ^ d.f
  fMask_lt : d.fMask < 2 ^ w

private theorem ClusterSafe.two_cap_lt {w : ℕ} {d : ClusterInput} (h : ClusterSafe w d) :
    8 ≤ d.slotCap ∧ 2 * d.slotCap ≤ 2 ^ w :=
  ⟨h.cap_ge_eight, h.two_cap_le⟩

/-- Whenever `0 < w₀`, `2 * w₀ ≤ w`, and `Fits w (base + space w w₀ n k)`, the quotient bit-width
`quotBits w₀ n` is strictly less than `w`. -/
theorem quotBits_lt_w_of_fits_space {base w w₀ n k : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hfit : Fits w (base + space w w₀ n k)) :
    quotBits w₀ n < w := by
  let b := quotBits w₀ n
  by_contra! hle
  have hb3 : b ≤ w₀ + 3 := quotBits_le_add_three w₀ n
  have hw6 : w ≤ 6 := by omega
  have hlog : Nat.log 2 (w / 2) < 2 :=
    Nat.log_lt_of_lt_pow (by omega) (by omega)
  have hp_le : slotPackShift b 1 w ≤ 1 := by
    have : slotPackShift b 1 w ≤ Nat.log 2 (w / 2) := min_le_right b _
    omega
  have hpow_le : 2 ^ (w - 1) ≤ packedWords b 1 w :=
    Nat.pow_le_pow_right two_pos (by omega)
  have hpow_w : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ w), pow_succ']
  have hlt : base + space w w₀ n k < 2 ^ w := hfit
  dsimp only [space, b] at hpow_le hlt
  omega

private theorem mkClusterInput_slotAddr_lt {base w w₀ n k bound : ℕ}
    (hsp : base + space w w₀ n k ≤ bound)
    (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k)) (opTag : ℕ) :
    let d := mkClusterInput base w w₀ n k q r opTag
    d.fullBase + (d.slotMask >>> d.pBit) < bound ∧
    d.occBase + (d.slotMask >>> d.pBit) < bound ∧
    d.runBase + (d.slotMask >>> d.pBit) < bound ∧
    d.remBase + (d.slotMask >>> d.pRem) < bound := by
  let b := quotBits w₀ n
  let maxSlot : Fin (2 ^ b) := ⟨2 ^ b - 1, Nat.sub_lt (Nat.two_pow_pos b) one_pos⟩
  have hbit : (2 ^ b - 1) >>> slotPackShift b 1 w < packedWords b 1 w :=
    shiftRight_lt_packedWords b 1 w maxSlot
  have hrem : (2 ^ b - 1) >>> slotPackShift b (remBits w₀ k) w <
      packedWords b (remBits w₀ k) w :=
    shiftRight_lt_packedWords b (remBits w₀ k) w maxSlot
  have hremEnd : remBase base w w₀ n + packedWords (quotBits w₀ n) (remBits w₀ k) w ≤ bound := by
    rwa [remBase_add_packedWords_eq]
  dsimp only [b, mkClusterInput, remBase, runBase, occBase] at hbit hrem hremEnd ⊢
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Every `mkClusterInput` record satisfies `ClusterSafe w` once `0 < w₀`, `2 * w₀ ≤ w`,
`Fits w (base + space w w₀ n k)`, and `opTag < 4`. -/
theorem clusterSafe_mkClusterInput {base w w₀ n k : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hfit : Fits w (base + space w w₀ n k))
    (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k))
    {opTag : ℕ} (hop : opTag < 4) :
    ClusterSafe w (mkClusterInput base w w₀ n k q r opTag) := by
  have hb_lt := quotBits_lt_w_of_fits_space hw₀ hw hfit
  have hf_pos := remBits_pos (k := k) hw₀
  have hfw₀ := remBits_le_w₀ w₀ k
  have hpow_b : 0 < 2 ^ quotBits w₀ n := Nat.two_pow_pos _
  have hpow_f : 0 < 2 ^ remBits w₀ k := Nat.two_pow_pos _
  have h8 : 8 ≤ 2 ^ quotBits w₀ n := Nat.pow_le_pow_right two_pos (three_le_quotBits w₀ n)
  have h2cap : 2 * 2 ^ quotBits w₀ n ≤ 2 ^ w := by
    simpa only [pow_succ'] using Nat.pow_le_pow_right two_pos hb_lt
  obtain ⟨h5, h6, h7, h8'⟩ := mkClusterInput_slotAddr_lt hfit.le q r opTag
  have hpBit_le : slotPackShift (quotBits w₀ n) 1 w ≤ quotBits w₀ n := min_le_left _ _
  have hpRem_le :
      slotPackShift (quotBits w₀ n) (remBits w₀ k) w ≤ quotBits w₀ n := min_le_left _ _
  have hpBit_pow := two_pow_slotPackShift_mul_le (b := quotBits w₀ n) (w := w) one_pos (by omega)
  have hpRem_mul := two_pow_slotPackShift_mul_le (b := quotBits w₀ n) (w := w) hf_pos (by omega)
  have hpow_pRem : 0 < 2 ^ slotPackShift (quotBits w₀ n) (remBits w₀ k) w := Nat.two_pow_pos _
  have hpow_pRem_le := Nat.pow_le_pow_right two_pos hpRem_le
  have hpow_f_le := Nat.pow_le_pow_right two_pos hfw₀
  have hpow_w₀_lt := Nat.pow_lt_pow_right one_lt_two (by omega : w₀ < w)
  refine ⟨by omega, hpow_b, q.isLt, Nat.le_sub_one_of_lt r.isLt, hop, h8, h2cap,
    Nat.sub_lt hpow_b one_pos, h5, h6, h7, h8',
    by change slotPackShift _ 1 w < w; omega,
    by change 2 ^ slotPackShift _ 1 w - 1 < w; omega,
    by change slotPackShift _ _ w < w; omega,
    by change 2 ^ slotPackShift _ _ w - 1 < 2 ^ w; omega,
    by change remBits w₀ k < w; omega, ?_,
    Nat.sub_lt hpow_f one_pos,
    by change 2 ^ remBits w₀ k - 1 < 2 ^ w; omega⟩
  change (2 ^ slotPackShift _ _ w - 1 + 1) * remBits w₀ k ≤ w
  rw [Nat.sub_add_cancel hpow_pRem]; omega

/-- Every encoded word of a `ClusterSafe w` input record fits in `w` bits. -/
theorem ClusterSafe.fits_encode {w : ℕ} {d : ClusterInput} (hcs : ClusterSafe w d)
    (i : Fin (WordEncoding.width ClusterInput)) :
    Fits w (WordEncoding.encode d i) := by
  have := hcs.pBit_lt.trans Nat.lt_two_pow_self
  have := hcs.pBitMask_lt.trans Nat.lt_two_pow_self
  have := hcs.pRem_lt.trans Nat.lt_two_pow_self
  have := hcs.f_lt.trans Nat.lt_two_pow_self
  have h5 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hcs.full_lt
  have h6 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hcs.occ_lt
  have h7 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hcs.run_lt
  have h8 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hcs.rem_lt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hcs
  obtain ⟨h0, h1, h2, h3, h4, h5', h6', h7', h8', h9, h10, h11, h12, h13, h14⟩ :
      Fits w d.qVal ∧ Fits w d.rVal ∧ Fits w d.opTag ∧ Fits w d.slotCap ∧ Fits w d.slotMask ∧
      Fits w d.fullBase ∧ Fits w d.occBase ∧ Fits w d.runBase ∧ Fits w d.remBase ∧ Fits w d.pBit ∧
      Fits w d.pBitMask ∧ Fits w d.pRem ∧ Fits w d.pRemMask ∧ Fits w d.f ∧ Fits w d.fMask := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fits
  fin_cases i
  exacts [h0, h1, h2, h3, h4, h5', h6', h7', h8', h9, h10, h11, h12, h13, h14]

/-! ## Section 2: Bit-packed accessor programs -/

private theorem masked_addr_lt {base idx mask sh bound : ℕ}
    (h : base + (mask >>> sh) < bound) :
    base + ((idx &&& mask) >>> sh) < bound := by
  have h1 : (idx &&& mask) >>> sh ≤ mask >>> sh := by
    simp only [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right Nat.and_le_right
  omega

/-- Read `isFull` at slot index `x.2 &&& d.slotMask`. -/
private def readFullProg (x : ClusterInput × ℕ) : Memory.Prog ℕ := do
  let idx := x.2 &&& x.1.slotMask
  let wVal ← Memory.read (x.1.fullBase + (idx >>> x.1.pBit))
  pure ((wVal >>> (idx &&& x.1.pBitMask)) &&& 1)

private theorem realizes_readFull :
    Realizes .exact readFullProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1) (fun _ _ => 0) := by
  realize
  · exact masked_addr_lt h.full_lt
  · exact h.one_lt_two_pow

/-- Read `isOcc` at slot index `x.2 &&& d.slotMask`. -/
private def readOccProg (x : ClusterInput × ℕ) : Memory.Prog ℕ := do
  let idx := x.2 &&& x.1.slotMask
  let wVal ← Memory.read (x.1.occBase + (idx >>> x.1.pBit))
  pure ((wVal >>> (idx &&& x.1.pBitMask)) &&& 1)

private theorem realizes_readOcc :
    Realizes .exact readOccProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1) (fun _ _ => 0) := by
  realize
  · exact masked_addr_lt h.occ_lt
  · exact h.one_lt_two_pow

/-- Read `isRunStart` at slot index `x.2 &&& d.slotMask`. -/
private def readRunStartProg (x : ClusterInput × ℕ) : Memory.Prog ℕ := do
  let idx := x.2 &&& x.1.slotMask
  let wVal ← Memory.read (x.1.runBase + (idx >>> x.1.pBit))
  pure ((wVal >>> (idx &&& x.1.pBitMask)) &&& 1)

private theorem realizes_readRunStart :
    Realizes .exact readRunStartProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1) (fun _ _ => 0) := by
  realize
  · exact masked_addr_lt h.run_lt
  · exact h.one_lt_two_pow

/-- Write `isFull` at slot index `slot &&& d.slotMask` with bit `bit`. -/
private def writeFullProg (x : ClusterInput × (ℕ × ℕ)) : Memory.Prog Unit :=
  let (d, slot, bit) := x
  do
    let idx := slot &&& d.slotMask
    let addr := d.fullBase + (idx >>> d.pBit)
    let sh := idx &&& d.pBitMask
    let oldWord ← Memory.read addr
    let oldBit := (oldWord >>> sh) &&& 1
    let newWord := oldWord ^^^ ((oldBit ^^^ bit) <<< sh)
    Memory.write addr newWord

private theorem realizes_writeFull :
    Realizes .exact writeFullProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1 ∧ x.2.2 < 2) (fun _ _ => 0) := by
  realize <;> (rcases d with ⟨d, slot, bit⟩; dsimp only at h ⊢) <;> first
    | exact masked_addr_lt h.1.full_lt
    | fits [(Nat.and_le_right (n := slot &&& d.slotMask)).trans_lt h.1.pBitMask_lt,
        show bit < 2 ^ 1 from h.2]

/-- Write `isOcc` at slot index `slot &&& d.slotMask` with bit `bit`. -/
private def writeOccProg (x : ClusterInput × (ℕ × ℕ)) : Memory.Prog Unit :=
  let (d, slot, bit) := x
  do
    let idx := slot &&& d.slotMask
    let addr := d.occBase + (idx >>> d.pBit)
    let sh := idx &&& d.pBitMask
    let oldWord ← Memory.read addr
    let oldBit := (oldWord >>> sh) &&& 1
    let newWord := oldWord ^^^ ((oldBit ^^^ bit) <<< sh)
    Memory.write addr newWord

private theorem realizes_writeOcc :
    Realizes .exact writeOccProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1 ∧ x.2.2 < 2) (fun _ _ => 0) := by
  realize <;> (rcases d with ⟨d, slot, bit⟩; dsimp only at h ⊢) <;> first
    | exact masked_addr_lt h.1.occ_lt
    | fits [(Nat.and_le_right (n := slot &&& d.slotMask)).trans_lt h.1.pBitMask_lt,
        show bit < 2 ^ 1 from h.2]

/-- Write `isRunStart` at slot index `slot &&& d.slotMask` with bit `bit`. -/
private def writeRunStartProg (x : ClusterInput × (ℕ × ℕ)) : Memory.Prog Unit :=
  let (d, slot, bit) := x
  do
    let idx := slot &&& d.slotMask
    let addr := d.runBase + (idx >>> d.pBit)
    let sh := idx &&& d.pBitMask
    let oldWord ← Memory.read addr
    let oldBit := (oldWord >>> sh) &&& 1
    let newWord := oldWord ^^^ ((oldBit ^^^ bit) <<< sh)
    Memory.write addr newWord

private theorem realizes_writeRunStart :
    Realizes .exact writeRunStartProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1 ∧ x.2.2 < 2) (fun _ _ => 0) := by
  realize <;> (rcases d with ⟨d, slot, bit⟩; dsimp only at h ⊢) <;> first
    | exact masked_addr_lt h.1.run_lt
    | fits [(Nat.and_le_right (n := slot &&& d.slotMask)).trans_lt h.1.pBitMask_lt,
        show bit < 2 ^ 1 from h.2]

private theorem rem_sh_add_le (idx : ℕ) {w mask f : ℕ} (hm : (mask + 1) * f ≤ w) :
    (idx &&& mask) * f + f ≤ w := by
  have := Nat.mul_le_mul_right f (Nat.and_le_right (n := idx) (m := mask))
  rw [Nat.add_one_mul] at hm
  omega

/-- Read an `f`-bit remainder entry from `d.remBase` at slot index `x.2 &&& d.slotMask`. -/
private def readRemProg (x : ClusterInput × ℕ) : Memory.Prog ℕ := do
  let idx := x.2 &&& x.1.slotMask
  let wVal ← Memory.read (x.1.remBase + (idx >>> x.1.pRem))
  pure ((wVal >>> ((idx &&& x.1.pRemMask) * x.1.f)) &&& x.1.fMask)

private theorem realizes_readRem :
    Realizes .exact readRemProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1) (fun _ _ => 0) := by
  realize
  · exact masked_addr_lt h.rem_lt
  · fits [h.f_lt, rem_sh_add_le (d.2 &&& d.1.slotMask) h.remPack_le]

/-- Write an `f`-bit remainder entry `val ≤ d.fMask` into `d.remBase` at `slot &&& d.slotMask`. -/
private def writeRemProg (x : ClusterInput × (ℕ × ℕ)) : Memory.Prog Unit :=
  let (d, slot, val) := x
  do
    let idx := slot &&& d.slotMask
    let addr := d.remBase + (idx >>> d.pRem)
    let sh := (idx &&& d.pRemMask) * d.f
    let oldWord ← Memory.read addr
    let oldLimb := (oldWord >>> sh) &&& d.fMask
    let newWord := oldWord ^^^ ((oldLimb ^^^ val) <<< sh)
    Memory.write addr newWord

private theorem realizes_writeRem :
    Realizes .exact writeRemProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1 ∧ x.2.2 ≤ x.1.fMask) (fun _ _ => 0) := by
  realize <;> (rcases d with ⟨d, slot, val⟩; dsimp only at h ⊢) <;> first
    | exact masked_addr_lt h.1.rem_lt
    | fits [h.1.f_lt, rem_sh_add_le (slot &&& d.slotMask) h.1.remPack_le, h.1.fMask_lt_f, h.2]

private theorem clientState_readFull (s : Memory.State) (x : ClusterInput × ℕ) :
    (Memory.spec 0).clientState s (readFullProg x) = s := rfl

private theorem clientResult_readOcc_le (s : Memory.State) (x : ClusterInput × ℕ) :
    (Memory.spec 0).clientResult s (readOccProg x) ≤ 1 :=
  Nat.and_le_right

private theorem clientState_readOcc (s : Memory.State) (x : ClusterInput × ℕ) :
    (Memory.spec 0).clientState s (readOccProg x) = s := rfl

private theorem clientResult_readRunStart_le (s : Memory.State) (x : ClusterInput × ℕ) :
    (Memory.spec 0).clientResult s (readRunStartProg x) ≤ 1 :=
  Nat.and_le_right

private theorem clientResult_readRem_le (s : Memory.State) (x : ClusterInput × ℕ) :
    (Memory.spec 0).clientResult s (readRemProg x) ≤ x.1.fMask :=
  Nat.and_le_right

/-! ## Section 3: Backward and forward cluster-extent discovery (`findClusterProg`) -/

/-- One step of backward cluster scan: reads `isFull` at `(q + 2^b - (cnt + 1)) &&& (2^b - 1)`
and updates `(cnt, rem)` to `(cnt, 0)` if empty or `(cnt + 1, rem - 1)` if full. -/
private def backLenStep (x : ClusterInput × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (d, cnt, rem) := x
  do
    let rawIdx ← pure (d.qVal + d.slotCap - (cnt + 1))
    let f' ← readFullProg (d, rawIdx)
    if f' = 0 then pure (cnt, 0) else pure (cnt + 1, rem - 1)

private theorem backLenStep_eq (x : ClusterInput × (ℕ × ℕ)) :
    backLenStep x =
      readFullProg (x.1, x.1.qVal + x.1.slotCap - (x.2.1 + 1)) >>=
        fun f' => if f' = 0 then pure (x.2.1, 0) else pure (x.2.1 + 1, x.2.2 - 1) :=
  rfl

private theorem clientResult_backLenStep (t : Memory.State) (x : ClusterInput × (ℕ × ℕ)) :
    (Memory.spec 0).clientResult t (backLenStep x) =
      if (Memory.spec 0).clientResult t
          (readFullProg (x.1, x.1.qVal + x.1.slotCap - (x.2.1 + 1))) = 0
      then (x.2.1, 0) else (x.2.1 + 1, x.2.2 - 1) := by
  rw [backLenStep_eq, clientResult_bind, clientState_readFull]
  split_ifs <;> rfl

private theorem clientState_backLenStep (t : Memory.State) (x : ClusterInput × (ℕ × ℕ)) :
    (Memory.spec 0).clientState t (backLenStep x) = t := by
  rw [backLenStep_eq, clientState_bind, clientState_readFull]
  split_ifs <;> rfl

/-- Backward cluster scan from `d.qVal` (`q.val`). -/
private def backLenProg (d : ClusterInput) : Memory.Prog (ℕ × ℕ) :=
  boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) backLenStep d d.slotCap (0, d.slotCap)

private theorem realizes_backLen :
    Realizes .exact backLenProg WordEncoding.encode WordEncoding.encode
      (fun w d _ => ClusterSafe w d) (fun _ _ => 0) := by
  realize [realizes_readFull]
  intro hv
  refine whileSafe_of_measure _ _ _ w d
    (fun m _ => m.1 + m.2 ≤ d.slotCap)
    (fun m _ => m.2)
    (fun m _ _ hz hg => by omega) ?_ (by omega) le_rfl hv
  rintro ⟨cnt, rem⟩ t hinv hg _
  have h2w := h.two_cap_lt
  have hd0 := h.q_lt
  refine ⟨⟨⟨by dsimp only; omega, by fits⟩, h, ?_⟩, ?_, ?_⟩
  · split_ifs
    exact ⟨by dsimp only at *; omega, by dsimp only at *; fits⟩
  all_goals (rw [clientResult_backLenStep]; dsimp only; split_ifs <;> omega)

private theorem clientResult_backLen_fst_le (s : Memory.State) (d : ClusterInput) :
    ((Memory.spec 0).clientResult s (backLenProg d)).1 ≤ d.slotCap := by
  dsimp only [backLenProg]
  have h := boundedWhile_invariant_of (fun _ (st : ℕ × ℕ) => 0 < st.2) backLenStep d
    (fun m _ => m.1 + m.2 ≤ d.slotCap)
    (fun ⟨cnt, rem⟩ t hinv hg => by
      rw [clientResult_backLenStep]
      dsimp only at *
      split_ifs <;> omega)
    d.slotCap (0, d.slotCap) s (by omega)
  omega

private theorem clientState_backLen (s : Memory.State) (d : ClusterInput) :
    (Memory.spec 0).clientState s (backLenProg d) = s :=
  clientState_boundedWhile_eq_of _ backLenStep d
    (fun _ t _ => clientState_backLenStep t _) _ _ s

/-- One step of forward cluster scan: reads `isFull` at `(q + cnt) &&& (2^b - 1)`
and updates `(cnt, rem)` to `(cnt, 0)` if empty or `(cnt + 1, rem - 1)` if full. -/
private def fwdLenStep (x : ClusterInput × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (d, cnt, rem) := x
  do
    let rawIdx ← pure (d.qVal + cnt)
    let f' ← readFullProg (d, rawIdx)
    if f' = 0 then pure (cnt, 0) else pure (cnt + 1, rem - 1)

private theorem clientResult_fwdLenStep (t : Memory.State) (x : ClusterInput × (ℕ × ℕ)) :
    (Memory.spec 0).clientResult t (fwdLenStep x) =
      if (Memory.spec 0).clientResult t (readFullProg (x.1, x.1.qVal + x.2.1)) = 0
      then (x.2.1, 0) else (x.2.1 + 1, x.2.2 - 1) := by
  change (Memory.spec 0).clientResult t (readFullProg (x.1, x.1.qVal + x.2.1) >>=
    (fun f' => if f' = 0 then pure (x.2.1, 0) else pure (x.2.1 + 1, x.2.2 - 1))) = _
  rw [clientResult_bind, clientState_readFull]
  split_ifs <;> rfl

private theorem clientState_fwdLenStep (t : Memory.State) (x : ClusterInput × (ℕ × ℕ)) :
    (Memory.spec 0).clientState t (fwdLenStep x) = t := by
  change (Memory.spec 0).clientState t (readFullProg (x.1, x.1.qVal + x.2.1) >>=
    (fun f' => if f' = 0 then pure (x.2.1, 0) else pure (x.2.1 + 1, x.2.2 - 1))) = _
  rw [clientState_bind, clientState_readFull]
  split_ifs <;> rfl

/-- Forward cluster scan from `d.qVal` (`q.val`) with remaining budget `d.slotCap - a`. -/
private def fwdLenProg (x : ClusterInput × ℕ) : Memory.Prog (ℕ × ℕ) :=
  boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) fwdLenStep x.1 x.1.slotCap (0, x.1.slotCap - x.2)

private theorem realizes_fwdLen :
    Realizes .exact fwdLenProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1 ∧ x.2 ≤ x.1.slotCap) (fun _ _ => 0) := by
  realize [realizes_readFull]
  · exact h.2
  · intro hv
    refine whileSafe_of_measure _ _ _ w d.1
      (fun m _ => m.1 + m.2 ≤ d.1.slotCap - d.2)
      (fun m _ => m.2)
      (fun m _ _ hz hg => by omega) ?_ (by omega) (by have := h.2; omega) hv
    rintro ⟨cnt, rem⟩ t hinv hg _
    have h2w := h.1.two_cap_lt
    have hd0 := h.1.q_lt
    have ha := h.2
    refine ⟨⟨by dsimp only; fits, h.1, ?_⟩, ?_, ?_⟩
    · split_ifs
      exact ⟨by dsimp only at *; omega, by dsimp only at *; fits⟩
    all_goals (rw [clientResult_fwdLenStep]; dsimp only; split_ifs <;> omega)

private theorem clientResult_fwdLen_fst_le (s : Memory.State) (x : ClusterInput × ℕ) :
    ((Memory.spec 0).clientResult s (fwdLenProg x)).1 ≤ x.1.slotCap - x.2 := by
  dsimp only [fwdLenProg]
  have h := boundedWhile_invariant_of (fun _ (st : ℕ × ℕ) => 0 < st.2) fwdLenStep x.1
    (fun m _ => m.1 + m.2 ≤ x.1.slotCap - x.2)
    (fun ⟨cnt, rem⟩ t hinv hg => by
      rw [clientResult_fwdLenStep]
      dsimp only at *
      split_ifs <;> omega)
    x.1.slotCap (0, x.1.slotCap - x.2) s (by omega)
  omega

private theorem clientState_fwdLen (s : Memory.State) (x : ClusterInput × ℕ) :
    (Memory.spec 0).clientState s (fwdLenProg x) = s :=
  clientState_boundedWhile_eq_of _ fwdLenStep x.1
    (fun _ t _ => clientState_fwdLenStep t _) _ _ s

/-- Find the cluster extent `(o, (a, ℓ))` around `d.qVal` (`q.val`). -/
private def findClusterProg (d : ClusterInput) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let backRes ← backLenProg d
  let fwdRes ← fwdLenProg (d, backRes.1)
  pure ((d.qVal + d.slotCap - backRes.1) &&& d.slotMask, (backRes.1, backRes.1 + fwdRes.1))

private theorem backLen_add_fwdLen_le (s : Memory.State) (d : ClusterInput) :
    ((Memory.spec 0).clientResult s (backLenProg d)).1 +
      ((Memory.spec 0).clientResult ((Memory.spec 0).clientState s (backLenProg d))
        (fwdLenProg (d, ((Memory.spec 0).clientResult s (backLenProg d)).1))).1 ≤ d.slotCap := by
  have ha := clientResult_backLen_fst_le s d
  have ht := clientResult_fwdLen_fst_le ((Memory.spec 0).clientState s (backLenProg d))
    (d, ((Memory.spec 0).clientResult s (backLenProg d)).1)
  dsimp only at ht
  omega

private theorem realizes_findCluster :
    Realizes .exact findClusterProg WordEncoding.encode WordEncoding.encode
      (fun w d _ => ClusterSafe w d) (fun _ _ => 0) := by
  realize [realizes_backLen, realizes_fwdLen]
  · exact h
  · exact clientResult_backLen_fst_le s d
  · have := clientResult_backLen_fst_le s d
    have := h.q_lt; have := h.two_cap_lt; omega
  · fits [h.q_lt, h.two_cap_le]
  · fits [backLen_add_fwdLen_le s d, h.two_cap_le]

private theorem clientResult_findCluster_bounds {w : ℕ} (s : Memory.State) (d : ClusterInput)
    (h : ClusterSafe w d) :
    let res := (Memory.spec 0).clientResult s (findClusterProg d)
    res.1 < d.slotCap ∧ res.2.1 ≤ res.2.2 ∧ res.2.2 ≤ d.slotCap := by
  dsimp only
  unfold findClusterProg
  rw [clientResult_bind, clientResult_bind,
    clientResult_pure]
  dsimp only
  exact ⟨Nat.and_le_right.trans_lt h.mask_lt, Nat.le_add_right _ _, backLen_add_fwdLen_le s d⟩

private theorem clientState_findCluster (s : Memory.State) (d : ClusterInput) :
    (Memory.spec 0).clientState s (findClusterProg d) = s := by
  unfold findClusterProg
  rw [clientState_bind, clientState_bind,
    clientState_pure, clientState_fwdLen, clientState_backLen]

/-! ## Section 4: Prefix `occBefore` and full cluster scan (`scanClusterProg`) -/

/-- One step of `occBefore` prefix scan: reads `isOcc` at `o + m` and increments `(m, occ)`. -/
private def occBeforeStep (x : (ClusterInput × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((d, o), m, occ) := x
  do
    let rawIdx ← pure (o + m)
    let occBit ← readOccProg (d, rawIdx)
    pure (m + 1, occ + occBit)

private theorem clientResult_occBeforeStep (t : Memory.State) (x : (ClusterInput × ℕ) × (ℕ × ℕ)) :
    (Memory.spec 0).clientResult t (occBeforeStep x) =
      (x.2.1 + 1, x.2.2 + (Memory.spec 0).clientResult t (readOccProg (x.1.1, x.1.2 + x.2.1))) :=
  rfl

private theorem clientState_occBeforeStep (t : Memory.State) (x : (ClusterInput × ℕ) × (ℕ × ℕ)) :
    (Memory.spec 0).clientState t (occBeforeStep x) = t :=
  rfl

/-- Compute `(a, occBefore st o a)` by iterating `occBeforeStep` `a` times from `(0, 0)`. -/
private def occBeforeProg (x : ClusterInput × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (d, o, a) := x
  iterate occBeforeStep (d, o) a (0, 0)

private theorem realizes_occBefore :
    Realizes .exact occBeforeProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1 ∧ x.2.1 < x.1.slotCap ∧ x.2.2 ≤ x.1.slotCap)
      (fun _ _ => 0) := by
  realize [realizes_readOcc]
  rcases d with ⟨d0, o, a⟩
  obtain ⟨hcs, ho, ha⟩ := h
  have h2w := hcs.two_cap_lt
  dsimp only at h2w ho ha
  refine iterationSafe_of_stepInv _ _ w (d0, o, a)
    (fun j (m : ℕ × ℕ) _ => m.1 + j = a ∧ m.2 ≤ m.1) ?_ ⟨by simp, by simp⟩
  rintro j ⟨m, occ⟩ t ⟨hmj, hocc⟩
  have hb := clientResult_readOcc_le t (d0, o + m)
  refine ⟨⟨by dsimp only at *; fits, hcs, by dsimp only at *; fits, by dsimp only at *; fits⟩, ?_⟩
  rw [clientResult_occBeforeStep]
  dsimp only at *
  omega

private theorem clientResult_occBefore_bounds (s : Memory.State) (x : ClusterInput × (ℕ × ℕ)) :
    let res := (Memory.spec 0).clientResult s (occBeforeProg x)
    res.1 = x.2.2 ∧ res.2 ≤ x.2.2 := by
  rcases x with ⟨d, o, a⟩
  exact iterate_fst_inv occBeforeStep (d, o) a (fun m occ _ => occ ≤ m)
    (fun m _ occ t hocc => by
      have hb := clientResult_readOcc_le t (d, o + m)
      rw [clientResult_occBeforeStep]
      exact ⟨rfl, by dsimp only; omega⟩)
    0 s le_rfl

private theorem clientState_occBefore (s : Memory.State) (x : ClusterInput × (ℕ × ℕ)) :
    (Memory.spec 0).clientState s (occBeforeProg x) = s :=
  clientState_iterate_eq_of occBeforeStep (x.1, x.2.1)
    (fun _ t => clientState_occBeforeStep t _) _ _ s

/-- Environment of the cluster scan `scanLoopProg`. The words are listed in the order
`((d, (o, (a, ℓ))), (occA, occA1))`. -/
@[ext] structure ScanEnv where
  /-- Cluster operation input. -/
  d : ClusterInput
  /-- Cluster start slot. -/
  o : ℕ
  /-- Offset of the target quotient within the cluster. -/
  a : ℕ
  /-- Cluster length. -/
  ℓ : ℕ
  /-- Occupied quotients before the target, `occBefore st o a`. -/
  occA : ℕ
  /-- Occupied quotients up to and including the target, `occBefore st o (a + 1)`. -/
  occA1 : ℕ

/-- The word layout of a `ScanEnv`. -/
@[expose] def ScanEnv.equiv : ScanEnv ≃ (ClusterInput × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ) where
  toFun env := ((env.d, (env.o, (env.a, env.ℓ))), (env.occA, env.occA1))
  invFun := fun ((d, (o, (a, ℓ))), (occA, occA1)) => ⟨d, o, a, ℓ, occA, occA1⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ScanEnv := .ofEquiv ScanEnv.equiv

/-- Loop state of the cluster scan after `i` slots. The words are listed in the order
`((i, (runs, occI)), ((s₀, s), (e, qFound)))`. -/
@[ext] structure ScanState where
  /-- Slots scanned so far. -/
  i : ℕ
  /-- Run starts among the scanned slots. -/
  runs : ℕ
  /-- Occupied quotients among the scanned slots. -/
  occI : ℕ
  /-- Start of the target run, `calcRunStart`. -/
  s₀ : ℕ
  /-- Insertion target slot, `calcTargetSlot`. -/
  s : ℕ
  /-- End of the shift for a delete, `calcDeleteStop`. -/
  e : ℕ
  /-- Whether the target remainder was found (`0` or `1`), `queryAnyPrefix`. -/
  qFound : ℕ

/-- The word layout of a `ScanState`. -/
@[expose] def ScanState.equiv : ScanState ≃ (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) where
  toFun m := ((m.i, (m.runs, m.occI)), ((m.s₀, m.s), (m.e, m.qFound)))
  invFun := fun ((i, (runs, occI)), ((s₀, s), (e, qFound))) => ⟨i, runs, occI, s₀, s, e, qFound⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ScanState := .ofEquiv ScanState.equiv

/-- Bounds on the scan environment at word width `w`. -/
private def ScanEnv.Safe (w : ℕ) (env : ScanEnv) : Prop :=
  ClusterSafe w env.d ∧ env.o < env.d.slotCap ∧ env.a ≤ env.ℓ ∧ env.ℓ ≤ env.d.slotCap ∧
    env.occA ≤ env.d.slotCap ∧ env.occA1 ≤ env.d.slotCap + 1

/-- Bounds kept by the scan state: the counters and targets are at most the slots scanned, the
delete stop is at most the cluster length, and `qFound` is a bit. -/
private def ScanState.Bounds (env : ScanEnv) (m : ScanState) : Prop :=
  m.runs ≤ m.i ∧ m.occI ≤ m.i ∧ m.s₀ ≤ m.i ∧ m.s ≤ m.i ∧ m.e ≤ env.ℓ ∧ m.qFound ≤ 1

/-- Safety predicate for one step of `scanLoopProg`. -/
private def ScanStepSafe (w : ℕ) (x : ScanEnv × ScanState) : Prop :=
  x.1.Safe w ∧ x.2.i < x.1.ℓ ∧ x.2.Bounds x.1

/-- The three bits and fields read at one slot of the scan. The words are listed in the order
`(occ, (run, rem))`. -/
@[ext] private structure ScanReads where
  /-- Occupied bit. -/
  occ : ℕ
  /-- Run-start bit. -/
  run : ℕ
  /-- Stored remainder. -/
  rem : ℕ

/-- The word layout of a `ScanReads`. -/
private def ScanReads.equiv : ScanReads ≃ ℕ × (ℕ × ℕ) where
  toFun r := (r.occ, (r.run, r.rem))
  invFun := fun (occ, (run, rem)) => ⟨occ, run, rem⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding ScanReads := .ofEquiv ScanReads.equiv

/-- Read the occupied bit, run-start bit and remainder at slot offset `o + i`. -/
private def scanStepReadsProg (x : ScanEnv × ScanState) : Memory.Prog ScanReads := do
  let rawIdx ← pure (x.1.o + x.2.i)
  let occBit ← readOccProg (x.1.d, rawIdx)
  let runBit ← readRunStartProg (x.1.d, rawIdx)
  let remVal ← readRemProg (x.1.d, rawIdx)
  pure ⟨occBit, runBit, remVal⟩

private theorem realizes_scanStepReads :
    Realizes .exact scanStepReadsProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.d ∧ x.1.o + x.2.i < 2 ^ w) (fun _ _ => 0) := by
  realize [realizes_readOcc, realizes_readRunStart, realizes_readRem]
  · exact h.2
  · exact h.1

private theorem clientResult_scanStepReads (t : Memory.State) (x : ScanEnv × ScanState) :
    (Memory.spec 0).clientResult t (scanStepReadsProg x) =
      ⟨(Memory.spec 0).clientResult t (readOccProg (x.1.d, x.1.o + x.2.i)),
        (Memory.spec 0).clientResult t (readRunStartProg (x.1.d, x.1.o + x.2.i)),
        (Memory.spec 0).clientResult t (readRemProg (x.1.d, x.1.o + x.2.i))⟩ :=
  rfl

private theorem clientState_scanStepReads (t : Memory.State) (x : ScanEnv × ScanState) :
    (Memory.spec 0).clientState t (scanStepReadsProg x) = t :=
  rfl

/-- Input of the target, stop and query updates in one step of `scanLoopProg`: the environment,
the state before the step, the run count including the current slot, and the current slot's
remainder. The words are listed in the order `((env, st), (runs, rem))`. -/
structure ScanStepCtx where
  /-- Scan environment. -/
  env : ScanEnv
  /-- State before the step. -/
  st : ScanState
  /-- Run starts up to and including the current slot. -/
  runs : ℕ
  /-- Remainder stored at the current slot. -/
  rem : ℕ

/-- The word layout of a `ScanStepCtx`. -/
@[expose] def ScanStepCtx.equiv : ScanStepCtx ≃ (ScanEnv × ScanState) × (ℕ × ℕ) where
  toFun c := ((c.env, c.st), (c.runs, c.rem))
  invFun := fun ((env, st), (runs, rem)) => ⟨env, st, runs, rem⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ScanStepCtx := .ofEquiv ScanStepCtx.equiv

/-- Update `(s₀, s)` during one step of `scanLoopProg`. -/
@[expose] def scanStepTargetProg (c : ScanStepCtx) : Memory.Prog (ℕ × ℕ) :=
  if c.runs ≤ c.env.occA then
    pure (c.st.s₀ + 1, c.st.s + 1)
  else if c.runs ≤ c.env.occA1 then
    if c.rem < c.env.d.rVal then pure (c.st.s₀, c.st.s + 1) else pure (c.st.s₀, c.st.s)
  else
    pure (c.st.s₀, c.st.s)

private theorem realizes_scanStepTarget :
    Realizes .exact scanStepTargetProg WordEncoding.encode WordEncoding.encode
      (fun w c _ => c.st.s₀ + 1 < 2 ^ w ∧ c.st.s + 1 < 2 ^ w)
      (fun _ _ => 0) := by
  realize <;> fits [h.1, h.2]

private theorem scanStepTargetProg_eq (c : ScanStepCtx) :
    scanStepTargetProg c = pure
      (if c.runs ≤ c.env.occA then c.st.s₀ + 1 else c.st.s₀,
        if c.runs ≤ c.env.occA ∨ (c.runs ≤ c.env.occA1 ∧ c.rem < c.env.d.rVal)
        then c.st.s + 1 else c.st.s) := by
  unfold scanStepTargetProg
  split_ifs <;> congr 1 <;> simp only [Prod.mk.injEq] <;> omega

/-- Update `e` (`calcDeleteStop`) during one step of `scanLoopProg`. -/
private def scanStepStopProg (c : ScanStepCtx) : Memory.Prog ℕ :=
  if c.env.a < c.st.i then
    if c.st.occI < c.runs then
      if c.st.e = c.env.ℓ then pure c.st.i else pure c.st.e
    else pure c.st.e
  else pure c.st.e

private theorem realizes_scanStepStop :
    Realizes .exact scanStepStopProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem scanStepStopProg_eq (c : ScanStepCtx) :
    scanStepStopProg c = pure
      (if c.env.a < c.st.i ∧ c.st.occI < c.runs ∧ c.st.e = c.env.ℓ
      then c.st.i else c.st.e) := by
  unfold scanStepStopProg
  split_ifs <;> congr 1 <;> tauto

/-- Update `qFound` (`queryAnyPrefix`) during one step of `scanLoopProg`. -/
@[expose] def scanStepQueryProg (c : ScanStepCtx) : Memory.Prog ℕ :=
  if c.env.occA < c.runs then
    if c.runs ≤ c.env.occA1 then
      if c.rem = c.env.d.rVal then pure 1 else pure c.st.qFound
    else pure c.st.qFound
  else pure c.st.qFound

theorem realizes_scanStepQuery :
    Realizes .exact scanStepQueryProg WordEncoding.encode WordEncoding.encode
      (fun w _ _ => 1 < 2 ^ w) (fun _ _ => 0) := by
  realize
  exact h

private theorem scanStepQueryProg_eq (c : ScanStepCtx) :
    scanStepQueryProg c = pure
      (if (c.env.occA < c.runs ∧ c.runs ≤ c.env.occA1) ∧ c.rem = c.env.d.rVal
      then 1 else c.st.qFound) := by
  unfold scanStepQueryProg
  split_ifs <;> congr 1 <;> omega

/-- One step of the cluster scan over `i ∈ [0, ℓ)`. -/
private def scanLoopStep (x : ScanEnv × ScanState) : Memory.Prog ScanState := do
  let reads ← scanStepReadsProg x
  let runs ← pure (x.2.runs + reads.run)
  let tgt ← scanStepTargetProg ⟨x.1, x.2, runs, reads.rem⟩
  let e ← scanStepStopProg ⟨x.1, x.2, runs, reads.rem⟩
  let qFound ← scanStepQueryProg ⟨x.1, x.2, runs, reads.rem⟩
  pure ⟨x.2.i + 1, runs, x.2.occI + reads.occ, tgt.1, tgt.2, e, qFound⟩

private theorem realizes_scanLoopStep :
    Realizes .exact scanLoopStep WordEncoding.encode WordEncoding.encode
      (fun w x _ => ScanStepSafe w x) (fun _ _ => 0) := by
  realize [realizes_scanStepReads, realizes_scanStepTarget, realizes_scanStepStop,
      realizes_scanStepQuery] <;> {
    rcases h with ⟨⟨hcs, ho, ha, hℓ, hoccA, hoccA1⟩, hi, hruns, hoccI, hs₀, hs, he, hq⟩
    have h2w := hcs.two_cap_lt
    have h1w := hcs.one_lt_two_pow
    first
    | exact hcs
    | exact h1w
    | {
        have hb_occ := clientResult_readOcc_le s (d.1.d, d.1.o + d.2.i)
        have hb_run := clientResult_readRunStart_le s (d.1.d, d.1.o + d.2.i)
        try rw [clientResult_scanStepReads]
        try dsimp only at *
        fits
      }
  }

private theorem clientState_scanLoopStep (t : Memory.State) (x : ScanEnv × ScanState) :
    (Memory.spec 0).clientState t (scanLoopStep x) = t := by
  simp only [scanLoopStep, scanStepTargetProg_eq, scanStepStopProg_eq, scanStepQueryProg_eq,
    pure_bind]
  rw [clientState_bind, clientState_scanStepReads, clientState_pure]

/-- One scan step advances `i` and keeps `ScanState.Bounds`. -/
private theorem clientResult_scanLoopStep_bounds (t : Memory.State) (x : ScanEnv × ScanState)
    (hi : x.2.i < x.1.ℓ) (hb : x.2.Bounds x.1) :
    let res := (Memory.spec 0).clientResult t (scanLoopStep x)
    res.i = x.2.i + 1 ∧ res.Bounds x.1 := by
  rcases hb with ⟨hruns, hoccI, hs₀, hs, he, hq⟩
  dsimp only
  simp only [scanLoopStep, scanStepTargetProg_eq, scanStepStopProg_eq, scanStepQueryProg_eq,
    pure_bind]
  rw [clientResult_bind, clientState_scanStepReads, clientResult_pure, clientResult_scanStepReads]
  dsimp only [ScanState.Bounds]
  have hb_occ := clientResult_readOcc_le t (x.1.d, x.1.o + x.2.i)
  have hb_run := clientResult_readRunStart_le t (x.1.d, x.1.o + x.2.i)
  split_ifs <;> refine ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Iterate `scanLoopStep` `ℓ` times from `⟨0, 0, 0, 0, 0, ℓ, 0⟩`. -/
private def scanLoopProg (env : ScanEnv) : Memory.Prog ScanState :=
  iterate scanLoopStep env env.ℓ ⟨0, 0, 0, 0, 0, env.ℓ, 0⟩

private theorem realizes_scanLoop :
    Realizes .exact scanLoopProg WordEncoding.encode WordEncoding.encode
      (fun w env _ => env.Safe w) (fun _ _ => 0) := by
  realize [realizes_scanLoopStep]
  refine iterationSafe_of_stepInv _ _ w d
    (fun j (m : ScanState) _ => m.i + j = d.ℓ ∧ m.Bounds d) ?_
    ⟨Nat.zero_add _, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le 1⟩
  rintro j m t ⟨hij, hb⟩
  have hi : m.i < d.ℓ := by omega
  obtain ⟨hi', hb'⟩ := clientResult_scanLoopStep_bounds t (d, m) hi hb
  dsimp only at hi'
  exact ⟨⟨h, hi, hb⟩, by omega, hb'⟩

private theorem clientResult_scanLoop_bounds (s : Memory.State) (env : ScanEnv) :
    let res := (Memory.spec 0).clientResult s (scanLoopProg env)
    res.i = env.ℓ ∧ res.Bounds env := by
  dsimp only [scanLoopProg]
  have h := iterate_invariant_of scanLoopStep env
    (fun j (m : ScanState) _ => m.i + j = env.ℓ ∧ m.Bounds env)
    (fun j m t ⟨hij, hb⟩ => by
      have hi : m.i < env.ℓ := by omega
      obtain ⟨hi', hb'⟩ := clientResult_scanLoopStep_bounds t (env, m) hi hb
      dsimp only at hi'
      exact ⟨by omega, hb'⟩)
    (n := env.ℓ) (a := ⟨0, 0, 0, 0, 0, env.ℓ, 0⟩) (s := s)
    ⟨Nat.zero_add _, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le 1⟩
  exact ⟨h.1, h.2⟩

private theorem clientState_scanLoop (s : Memory.State) (env : ScanEnv) :
    (Memory.spec 0).clientState s (scanLoopProg env) = s :=
  clientState_iterate_eq_of scanLoopStep env (fun _ t => clientState_scanLoopStep t _) _ _ s

/-- Result of the full cluster scan `scanClusterProg`. The words are listed in the order
`(occQ, ((s₀, s), (e, qFound)))`. -/
@[ext] private structure ScanResult where
  /-- Whether the target quotient is occupied (`0` or `1`). -/
  occQ : ℕ
  /-- Start of the target run, `calcRunStart`. -/
  s₀ : ℕ
  /-- Insertion target slot, `calcTargetSlot`. -/
  s : ℕ
  /-- End of the shift for a delete, `calcDeleteStop`. -/
  e : ℕ
  /-- Whether the target remainder was found (`0` or `1`), `queryAnyPrefix`. -/
  qFound : ℕ

/-- The word layout of a `ScanResult`. -/
private def ScanResult.equiv : ScanResult ≃ ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) where
  toFun r := (r.occQ, ((r.s₀, r.s), (r.e, r.qFound)))
  invFun := fun (occQ, ((s₀, s), (e, qFound))) => ⟨occQ, s₀, s, e, qFound⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding ScanResult := .ofEquiv ScanResult.equiv

/-- Bounds on a scan of a cluster of length `ℓ`: the two flags are bits and the run start,
target slot and delete stop are at most `ℓ`. -/
private def ScanResult.Bounds (ℓ : ℕ) (r : ScanResult) : Prop :=
  r.occQ ≤ 1 ∧ r.s₀ ≤ ℓ ∧ r.s ≤ ℓ ∧ r.e ≤ ℓ ∧ r.qFound ≤ 1

/-- Full cluster scan of the cluster at `x = (d, (o, (a, ℓ)))`. -/
private def scanClusterProg (x : ClusterInput × (ℕ × (ℕ × ℕ))) : Memory.Prog ScanResult :=
  let (d, o, a, ℓ) := x
  do
    let occRes ← occBeforeProg (d, (o, a))
    let occQ ← readOccProg (d, d.qVal)
    let occA1 ← pure (occRes.2 + occQ)
    let m ← scanLoopProg ⟨d, o, a, ℓ, occRes.2, occA1⟩
    pure ⟨occQ, m.s₀, m.s, m.e, m.qFound⟩

private theorem realizes_scanCluster :
    Realizes .exact scanClusterProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1 ∧ x.2.1 < x.1.slotCap ∧
        x.2.2.1 ≤ x.2.2.2 ∧ x.2.2.2 ≤ x.1.slotCap) (fun _ _ => 0) := by
  realize [realizes_occBefore, realizes_readOcc, realizes_scanLoop] <;> {
    first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1.trans h.2.2.2
    | {
        have h_occ := (clientResult_occBefore_bounds s (d.1, d.2.1, d.2.2.1)).2
        have h_occQ := clientResult_readOcc_le s (d.1, d.1.qVal)
        rw [clientState_occBefore]
        rcases d with ⟨d0, o, a, ℓ⟩; rcases h with ⟨hcs, ho, ha, hℓ⟩
        have h2w := hcs.two_cap_lt
        first
        | (dsimp only at h2w ha hℓ h_occ h_occQ ⊢; fits)
        | exact ⟨hcs, ho, ha, hℓ, by dsimp only at *; omega, by dsimp only at *; omega⟩
      }
  }

private theorem clientResult_scanCluster_bounds (s : Memory.State)
    (x : ClusterInput × (ℕ × (ℕ × ℕ))) :
    ((Memory.spec 0).clientResult s (scanClusterProg x)).Bounds x.2.2.2 := by
  rcases x with ⟨d, o, a, ℓ⟩
  unfold scanClusterProg
  rw [clientResult_bind, clientState_occBefore,
    clientResult_bind, clientState_readOcc,
    clientResult_bind, clientResult_pure, clientState_pure,
    clientResult_bind, clientState_scanLoop, clientResult_pure]
  have h_occQ := clientResult_readOcc_le s (d, d.qVal)
  obtain ⟨hi, _, _, hs₀, hs, he, hq⟩ := clientResult_scanLoop_bounds s
    ⟨d, o, a, ℓ,
      ((Memory.spec 0).clientResult s (occBeforeProg (d, o, a))).2,
      ((Memory.spec 0).clientResult s (occBeforeProg (d, o, a))).2 +
        (Memory.spec 0).clientResult s (readOccProg (d, d.qVal))⟩
  exact ⟨h_occQ, by dsimp only at hi ⊢; omega, by dsimp only at hi ⊢; omega, he, hq⟩

/-! ## Section 5: Right-Shift Loop and `insertAfterScanProg` -/

/-- One step of the right-shift loop: copies `(isRunStart, remAt)` from `o + (pos - 1)` to
`o + pos` and decrements `pos`. -/
private def shiftRightStep (x : (ClusterInput × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((d, o), pos) := x
  do
    let src ← pure (o + (pos - 1))
    let dst ← pure (o + pos)
    let runBit ← readRunStartProg (d, src)
    let remVal ← readRemProg (d, src)
    let _ ← writeRunStartProg (d, (dst, runBit))
    let _ ← writeRemProg (d, (dst, remVal))
    pure (pos - 1)

private theorem realizes_shiftRightStep :
    Realizes .exact shiftRightStep WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.1 ∧ x.1.2 < x.1.1.slotCap ∧ 1 ≤ x.2 ∧ x.2 ≤ x.1.1.slotCap)
      (fun _ _ => 0) := by
  realize [realizes_readRunStart, realizes_readRem, realizes_writeRunStart, realizes_writeRem] <;> {
    rcases d with ⟨⟨d0, o⟩, pos⟩
    rcases h with ⟨hcs, ho, h1, hpos⟩
    have h2w := hcs.two_cap_lt
    first
    | exact hcs
    | {
        have hb_run := clientResult_readRunStart_le s (d0, o + (pos - 1))
        have hb_rem := clientResult_readRem_le
          ((Memory.spec 0).clientState s (readRunStartProg (d0, o + (pos - 1))))
          (d0, o + (pos - 1))
        dsimp only at *
        first | fits [hcs.fMask_lt] | omega
      }
  }

private theorem clientResult_shiftRightStep (t : Memory.State) (x : (ClusterInput × ℕ) × ℕ) :
    (Memory.spec 0).clientResult t (shiftRightStep x) = x.2 - 1 :=
  rfl

/-- Iterate `shiftRightStep` `count` times starting at `pos`. -/
private def shiftRightProg (x : (ClusterInput × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let (env, pos, count) := x
  iterate shiftRightStep env count pos

private theorem realizes_shiftRight :
    Realizes .exact shiftRightProg WordEncoding.encode WordEncoding.encode
      (fun w x _ =>
        ClusterSafe w x.1.1 ∧ x.1.2 < x.1.1.slotCap ∧ x.2.2 ≤ x.2.1 ∧ x.2.1 ≤ x.1.1.slotCap)
      (fun _ _ => 0) := by
  realize [realizes_shiftRightStep]
  refine iterationSafe_of_stepInv _ _ w d
    (fun j (pos : ℕ) _ => j ≤ pos ∧ pos ≤ d.2.1)
    ?_ ⟨h.2.2.1, le_rfl⟩
  rintro j pos t ⟨hj, hpos⟩
  rcases h with ⟨hcs, ho, hle, hmax⟩
  refine ⟨⟨hcs, ho, by change 1 ≤ pos; omega, by change pos ≤ d.1.1.slotCap; omega⟩, ?_⟩
  rw [clientResult_shiftRightStep]
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- Clear old `isRunStart` at `o + s₀` when `occQ = 1` and `s = s₀`. -/
private def insertClearOldProg (x : (ClusterInput × ℕ) × (ℕ × (ℕ × ℕ))) : Memory.Prog Unit :=
  let ((d, o), occQ, s₀, s) := x
  do
    let idx ← pure (o + s₀)
    let z ← pure 0
    if occQ = 1 then
      if s = s₀ then
        writeRunStartProg (d, (idx, z))
      else
        pure ()
    else
      pure ()

private theorem realizes_insertClearOld :
    Realizes .exact insertClearOldProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.1 ∧ x.1.2 + x.2.2.1 < 2 ^ w) (fun _ _ => 0) := by
  realize [realizes_writeRunStart] <;> {
    rcases h with ⟨hcs, hlt⟩
    have h1w := hcs.one_lt_two_pow
    first
    | exact hcs
    | exact hlt
    | exact h1w
    | { omega }
  }

/-- Write the newly inserted slot at `o + s`, set `isOcc` at `q`, and set `isFull` at `o + ℓ`. -/
private def insertWriteNewProg (x : (ClusterInput × ℕ) × ((ℕ × ℕ) × ℕ)) : Memory.Prog ℕ :=
  let ((d, o), (s₀, s), ℓ) := x
  do
    let isStart ← pure (if s = s₀ then 1 else 0)
    let dstS ← pure (o + s)
    let dstL ← pure (o + ℓ)
    let one ← pure 1
    let _ ← writeRunStartProg (d, (dstS, isStart))
    let _ ← writeRemProg (d, (dstS, d.rVal))
    let _ ← writeOccProg (d, (d.qVal, one))
    let _ ← writeFullProg (d, (dstL, one))
    pure 0

private theorem realizes_insertWriteNew :
    Realizes .exact insertWriteNewProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.1 ∧ x.1.2 < x.1.1.slotCap ∧
        x.2.1.2 ≤ x.2.2 ∧ x.2.2 ≤ x.1.1.slotCap) (fun _ _ => 0) := by
  realize [realizes_writeRunStart, realizes_writeRem, realizes_writeOcc, realizes_writeFull] <;> {
    rcases d with ⟨⟨d0, o⟩, ⟨s₀, s_idx⟩, ℓ⟩
    rcases h with ⟨hcs, ho, hs, hℓ⟩
    have h2w := hcs.two_cap_lt
    have h1w := hcs.one_lt_two_pow
    have hq := hcs.q_lt
    have hr := hcs.r_le
    first
    | exact hcs
    | exact h1w
    | {
        dsimp only at *
        (try split_ifs) <;> first | fits [hcs.fMask_lt] | omega
      }
  }

/-- Post-scan phase of `insertCluster`: clear old run-start if superseded, right-shift
`[s .. ℓ)`, and write the new entry and metadata bits. -/
private def insertAfterScanProg (x : (ClusterInput × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    Memory.Prog ℕ :=
  let (env, (occQ, ℓ), (s₀, s)) := x
  do
    let _ ← insertClearOldProg (env, (occQ, (s₀, s)))
    let count ← pure (ℓ - s)
    let _ ← shiftRightProg (env, (ℓ, count))
    insertWriteNewProg (env, ((s₀, s), ℓ))

private theorem realizes_insertAfterScan :
    Realizes .exact insertAfterScanProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.1 ∧ x.1.2 < x.1.1.slotCap ∧
        x.2.2.1 ≤ x.2.1.2 ∧ x.2.2.2 ≤ x.2.1.2 ∧ x.2.1.2 ≤ x.1.1.slotCap) (fun _ _ => 0) := by
  realize [realizes_insertClearOld, realizes_shiftRight, realizes_insertWriteNew] <;> {
    rcases d with ⟨⟨d0, o⟩, ⟨occQ, ℓ⟩, ⟨s₀, s_idx⟩⟩
    rcases h with ⟨hcs, ho, hs₀, hs, hℓ⟩
    have h2w := hcs.two_cap_lt
    first
    | exact hcs
    | exact ho
    | exact hs
    | exact hℓ
    | { dsimp only at *; first | fits | omega }
  }

/-! ## Section 6: Left-Shift Loop and `deleteAfterScanProg` -/

/-- One step of the left-shift loop: copies `(isRunStart, remAt)` from `o + (pos + 1)` to
`o + pos` and increments `pos`. -/
private def shiftLeftStep (x : (ClusterInput × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((d, o), pos) := x
  do
    let src ← pure (o + (pos + 1))
    let dst ← pure (o + pos)
    let runBit ← readRunStartProg (d, src)
    let remVal ← readRemProg (d, src)
    let _ ← writeRunStartProg (d, (dst, runBit))
    let _ ← writeRemProg (d, (dst, remVal))
    pure (pos + 1)

private theorem realizes_shiftLeftStep :
    Realizes .exact shiftLeftStep WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.1 ∧ x.1.2 < x.1.1.slotCap ∧ x.2 + 1 ≤ x.1.1.slotCap)
      (fun _ _ => 0) := by
  realize [realizes_readRunStart, realizes_readRem, realizes_writeRunStart, realizes_writeRem] <;> {
    rcases d with ⟨⟨d0, o⟩, pos⟩
    rcases h with ⟨hcs, ho, hpos⟩
    have h2w := hcs.two_cap_lt
    first
    | exact hcs
    | {
        have hb_run := clientResult_readRunStart_le s (d0, o + (pos + 1))
        have hb_rem := clientResult_readRem_le
          ((Memory.spec 0).clientState s (readRunStartProg (d0, o + (pos + 1))))
          (d0, o + (pos + 1))
        dsimp only at *
        first | fits [hcs.fMask_lt] | omega
      }
  }

private theorem clientResult_shiftLeftStep (t : Memory.State) (x : (ClusterInput × ℕ) × ℕ) :
    (Memory.spec 0).clientResult t (shiftLeftStep x) = x.2 + 1 :=
  rfl

/-- Iterate `shiftLeftStep` `count` times starting at `pos`. -/
private def shiftLeftProg (x : (ClusterInput × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let (env, pos, count) := x
  iterate shiftLeftStep env count pos

private theorem realizes_shiftLeft :
    Realizes .exact shiftLeftProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.1 ∧ x.1.2 < x.1.1.slotCap ∧ x.2.1 + x.2.2 ≤ x.1.1.slotCap)
      (fun _ _ => 0) := by
  realize [realizes_shiftLeftStep]
  refine iterationSafe_of_stepInv _ _ w d
    (fun j (pos : ℕ) _ => pos + j ≤ d.1.1.slotCap)
    ?_ h.2.2
  rintro j pos t hpos
  rcases h with ⟨hcs, ho, _⟩
  refine ⟨⟨hcs, ho, by change pos + 1 ≤ d.1.1.slotCap; omega⟩, ?_⟩
  rw [clientResult_shiftLeftStep]
  dsimp only at *
  omega

/-- Compute `hasMore = (decide (s₀ + 1 < e) && !st.isRunStart (probeSlot b o (s₀ + 1))).toNat`. -/
private def deleteHasMoreProg (x : (ClusterInput × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let ((d, o), s₀, e) := x
  if s₀ + 1 < e then do
    let rNext ← readRunStartProg (d, o + (s₀ + 1))
    if rNext = 0 then pure 1 else pure 0
  else
    pure 0

private theorem realizes_deleteHasMore :
    Realizes .exact deleteHasMoreProg WordEncoding.encode WordEncoding.encode
      (fun w x _ =>
        ClusterSafe w x.1.1 ∧ x.1.2 < x.1.1.slotCap ∧
          x.2.1 ≤ x.1.1.slotCap ∧ x.2.2 ≤ x.1.1.slotCap)
      (fun _ _ => 0) := by
  realize [realizes_readRunStart] <;> {
    rcases d with ⟨⟨d0, o⟩, s₀, e⟩
    rcases h with ⟨hcs, ho, hs₀, he⟩
    have h2w := hcs.two_cap_lt
    have h1w := hcs.one_lt_two_pow
    dsimp only at *
    first | exact hcs | exact h1w | fits
  }

/-- Update `isOcc` at `q` or `isRunStart` at `o + s₀` after `shiftLeft`. -/
private def deleteUpdateRunProg (x : (ClusterInput × ℕ) × (ℕ × (ℕ × ℕ))) : Memory.Prog Unit :=
  let ((d, o), hasMore, s₀, s) := x
  do
    let idx ← pure (o + s₀)
    let z ← pure 0
    let one ← pure 1
    if hasMore = 0 then
      writeOccProg (d, (d.qVal, z))
    else if s = s₀ then
      writeRunStartProg (d, (idx, one))
    else
      pure ()

private theorem realizes_deleteUpdateRun :
    Realizes .exact deleteUpdateRunProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.1 ∧ x.1.2 + x.2.2.1 < 2 ^ w) (fun _ _ => 0) := by
  realize [realizes_writeOcc, realizes_writeRunStart] <;> {
    rcases h with ⟨hcs, hlt⟩
    have h1w := hcs.one_lt_two_pow
    have hq := hcs.q_lt
    first
    | exact hcs
    | exact hlt
    | exact h1w
    | { omega }
  }

/-- Clear `(isFull, isRunStart, remAt)` at `o + (e - 1)`. -/
private def deleteClearEndProg (x : (ClusterInput × ℕ) × ℕ) : Memory.Prog Unit :=
  let ((d, o), e) := x
  do
    let rawEnd ← pure (o + (e - 1))
    let z ← pure 0
    let _ ← writeFullProg (d, (rawEnd, z))
    let _ ← writeRunStartProg (d, (rawEnd, z))
    writeRemProg (d, (rawEnd, z))

private theorem realizes_deleteClearEnd :
    Realizes .exact deleteClearEndProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.1 ∧ x.1.2 < x.1.1.slotCap ∧ 1 ≤ x.2 ∧ x.2 ≤ x.1.1.slotCap)
      (fun _ _ => 0) := by
  realize [realizes_writeFull, realizes_writeRunStart, realizes_writeRem] <;> {
    rcases d with ⟨⟨d0, o⟩, e⟩
    rcases h with ⟨hcs, ho, h1, he⟩
    have h2w := hcs.two_cap_lt
    dsimp only at *
    first | exact hcs | fits | omega
  }

/-- Post-scan phase of `deleteCluster`: compute `hasMore`, left-shift `[s + 1 .. e)`, update
`isOcc` / `isRunStart`, and clear `o + (e - 1)`. -/
private def deleteAfterScanProg (x : (ClusterInput × ℕ) × ((ℕ × ℕ) × ℕ)) : Memory.Prog ℕ :=
  let (env, (s₀, s), e) := x
  if s < e then do
    let hasMore ← deleteHasMoreProg (env, (s₀, e))
    let count ← pure (e - 1 - s)
    let _ ← shiftLeftProg (env, (s, count))
    let _ ← deleteUpdateRunProg (env, (hasMore, (s₀, s)))
    let _ ← deleteClearEndProg (env, e)
    pure 0
  else
    pure 0

private theorem realizes_deleteAfterScan :
    Realizes .exact deleteAfterScanProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.1 ∧ x.1.2 < x.1.1.slotCap ∧
        x.2.1.1 ≤ x.1.1.slotCap ∧ x.2.1.2 ≤ x.1.1.slotCap ∧ x.2.2 ≤ x.1.1.slotCap)
      (fun _ _ => 0) := by
  realize [realizes_deleteHasMore, realizes_shiftLeft, realizes_deleteUpdateRun,
      realizes_deleteClearEnd] <;> {
    rcases d with ⟨⟨d0, o⟩, ⟨s₀, s_idx⟩, e⟩
    rcases h with ⟨hcs, ho, hs₀, hs, he⟩
    have h2w := hcs.two_cap_lt
    first
    | exact hcs
    | exact ho
    | exact hs₀
    | exact he
    | { dsimp only at *; first | fits | omega }
  }

/-! ## Section 7: Unified Cluster Operation `clusterOpProg` -/

/-- Dispatch after `findClusterProg` and `scanClusterProg` based on `d.opTag`
(`0 = insert`, `1 = delete`, `2 = query`). Every value of `d.opTag` other than `0` and `1` takes the
query branch. -/
private def clusterDispatchProg
    (x : (ClusterInput × (ℕ × (ℕ × ℕ))) × ScanResult) : Memory.Prog ℕ :=
  let ((d, o, _, ℓ), scan) := x
  if d.opTag = 0 then
    insertAfterScanProg ((d, o), ((scan.occQ, ℓ), (scan.s₀, scan.s)))
  else if d.opTag = 1 then
    deleteAfterScanProg ((d, o), ((scan.s₀, scan.s), scan.e))
  else
    pure (scan.occQ * scan.qFound)

private theorem realizes_clusterDispatch :
    Realizes .exact clusterDispatchProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.1 ∧ x.1.2.1 < x.1.1.slotCap ∧ x.1.2.2.2 ≤ x.1.1.slotCap ∧
        x.2.Bounds x.1.2.2.2) (fun _ _ => 0) := by
  realize [realizes_insertAfterScan, realizes_deleteAfterScan] <;> {
    rcases d with ⟨⟨d0, o, a, ℓ⟩, scan⟩
    rcases h with ⟨hcs, ho, hℓ, hoccQ, hs₀, hs, he, hqFound⟩
    have h1w := hcs.one_lt_two_pow
    dsimp only at *
    first
    | exact hcs
    | exact ho
    | exact hs₀
    | exact hs
    | exact hℓ
    | { have := Nat.mul_le_mul hoccQ hqFound; first | fits | omega }
  }

/-- Unified deterministic cluster operation (`0 = insert`, `1 = delete`, `2 = query`). -/
def clusterOpProg (d : ClusterInput) : Memory.Prog ℕ := do
  let ext ← findClusterProg d
  let scan ← scanClusterProg (d, ext)
  clusterDispatchProg ((d, ext), scan)

theorem realizes_clusterOp :
    Realizes .exact clusterOpProg WordEncoding.encode WordEncoding.encode
      (fun w d _ => ClusterSafe w d) (fun _ _ => 0) := by
  realize [realizes_findCluster, realizes_scanCluster, realizes_clusterDispatch] <;> {
    have hcs := h
    have h_ext := clientResult_findCluster_bounds s d h
    have h_scan := clientResult_scanCluster_bounds s
      (d, (Memory.spec 0).clientResult s (findClusterProg d))
    try rw [clientState_findCluster]
    dsimp only at h_ext ⊢
    first
    | exact hcs
    | exact h_ext.1
    | exact h_ext.2.1
    | exact h_ext.2.2
    | exact h_scan
  }

/-! ## Section 8: Framed Memory Specifications for `clusterOpProg` -/

theorem validHistory_scanStepQuery (w : ℕ) (s : Memory.State) (x : ScanStepCtx) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (scanStepQueryProg x)) := by
  rw [scanStepQueryProg_eq]
  trivial

@[simp] theorem memoryCost_scanStepQuery (x : ScanStepCtx) (s : Memory.State) :
    memoryCost (scanStepQueryProg x) s = 0 := by
  rw [scanStepQueryProg_eq]
  rfl

/-- Cyclic slot `⟨idx &&& (2 ^ b - 1), _⟩ : Fin (2 ^ b)`. -/
private def maskedSlot (b idx : ℕ) : Fin (2 ^ b) :=
  ⟨idx &&& (2 ^ b - 1), Nat.and_lt_two_pow idx (Nat.sub_lt (Nat.two_pow_pos b) one_pos)⟩

@[simp] private theorem maskedSlot_val (b idx : ℕ) :
    (maskedSlot b idx).val = idx &&& (2 ^ b - 1) := rfl

@[simp] private theorem maskedSlot_fin {b : ℕ} (q : Fin (2 ^ b)) :
    maskedSlot b q.val = q := by
  ext; simp only [maskedSlot_val, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt q.isLt]

private theorem maskedSlot_probeSlot {b : ℕ} (o : Fin (2 ^ b)) (m : ℕ) :
    maskedSlot b (o.val + m) = probeSlot b o m :=
  Fin.ext (add_and_eq_probeSlot_val o m)

private theorem maskedSlot_backSlot {b : ℕ} (q : Fin (2 ^ b)) {a : ℕ} (ha : a ≤ 2 ^ b) :
    maskedSlot b (q.val + 2 ^ b - a) = backSlot b q a :=
  Fin.ext (add_sub_and_eq_backSlot_val q ha)

/-- `SlotFrame base w w₀ n k s₁ s₂` states that `s₂` preserves `s₁.frontier` and modifies `mem`
only within the four packed slot arrays `[fullBase base w w₀ n, base + space w w₀ n k)`. -/
@[expose] def SlotFrame (base w w₀ n k : ℕ) (s₁ s₂ : Memory.State) : Prop :=
  s₂.frontier = s₁.frontier ∧
  ∀ a, (a < fullBase base w w₀ n ∨ base + space w w₀ n k ≤ a) → s₂.mem a = s₁.mem a

theorem SlotFrame.refl (base w w₀ n k : ℕ) (s : Memory.State) :
    SlotFrame base w w₀ n k s s :=
  ⟨rfl, fun _ _ => rfl⟩

theorem SlotFrame.trans {base w w₀ n k : ℕ} {s₁ s₂ s₃ : Memory.State}
    (h₁₂ : SlotFrame base w w₀ n k s₁ s₂) (h₂₃ : SlotFrame base w w₀ n k s₂ s₃) :
    SlotFrame base w w₀ n k s₁ s₃ :=
  ⟨h₂₃.1.trans h₁₂.1, fun a ha => (h₂₃.2 a ha).trans (h₁₂.2 a ha)⟩

private abbrev slotRegion (base w w₀ n k : ℕ) : Set ℕ :=
  Set.Ico (fullBase base w w₀ n) (base + space w w₀ n k)

/-- Minimal word-width bounds required by bit-packed writes in `clusterOpProg` at width `W`. -/
private structure WriteWidthSafe (W : ℕ) (d : ClusterInput) : Prop where
  pBitMask_lt : d.pBitMask < W
  remPack_le : (d.pRemMask + 1) * d.f ≤ W
  fMask_lt_f : d.fMask < 2 ^ d.f

private theorem ClusterSafe.writeWidthSafe {W : ℕ} {d : ClusterInput}
    (hcs : ClusterSafe W d) : WriteWidthSafe W d :=
  ⟨hcs.pBitMask_lt, hcs.remPack_le, hcs.fMask_lt_f⟩

/-! ### 8.1 Allocation-free local execution transfer across frontier padding -/

private inductive NoAlloc : {α : Type} → Memory.Prog α → Prop
  | pure {α : Type} (a : α) : NoAlloc (.pure a)
  | read {α : Type} (addr : ℕ) (k : ℕ → Memory.Prog α) :
      (∀ v, NoAlloc (k v)) → NoAlloc (.liftBind (.read addr) k)
  | write {α : Type} (addr val : ℕ) (k : Unit → Memory.Prog α) :
      (∀ u, NoAlloc (k u)) → NoAlloc (.liftBind (.write addr val) k)

private theorem NoAlloc.of_pure {α : Type} (a : α) : NoAlloc (Pure.pure a) := .pure a

private theorem NoAlloc.of_read (a : ℕ) : NoAlloc (Memory.read a) := .read a _ .pure

private theorem NoAlloc.of_write (a v : ℕ) : NoAlloc (Memory.write a v) := .write a v _ .pure

private theorem NoAlloc.bind {α β : Type} {p : Memory.Prog α} {k : α → Memory.Prog β}
    (hp : NoAlloc p) (hk : ∀ a, NoAlloc (k a)) : NoAlloc (p >>= k) := by
  change NoAlloc (p.bind k)
  induction hp with
  | pure a => exact hk a
  | read addr _ _ ih => exact .read addr _ ih
  | write addr val _ _ ih => exact .write addr val _ ih

private theorem NoAlloc.iterate {δ σ : Type} {body : δ × σ → Memory.Prog σ} {d : δ}
    (hb : ∀ a, NoAlloc (body (d, a))) : ∀ n a, NoAlloc (Realization.iterate body d n a)
  | 0, a => .of_pure a
  | n + 1, a => (hb a).bind (NoAlloc.iterate hb n)

private theorem NoAlloc.boundedWhile {δ σ : Type} {g : δ → σ → Prop} [∀ d a, Decidable (g d a)]
    {body : δ × σ → Memory.Prog σ} {d : δ}
    (hb : ∀ a, NoAlloc (body (d, a))) : ∀ n a, NoAlloc (Realization.boundedWhile g body d n a)
  | 0, a => .of_pure a
  | n + 1, a => by
    dsimp only [Realization.boundedWhile]
    split_ifs
    exacts [(hb a).bind (NoAlloc.boundedWhile hb n), .of_pure a]

private theorem noAlloc_clusterOpProg (d : ClusterInput) : NoAlloc (clusterOpProg d) := by
  have hrf (x) : NoAlloc (readFullProg x) := (NoAlloc.of_read _).bind fun _ => .of_pure _
  have hro (x) : NoAlloc (readOccProg x) := (NoAlloc.of_read _).bind fun _ => .of_pure _
  have hrrs (x) : NoAlloc (readRunStartProg x) := (NoAlloc.of_read _).bind fun _ => .of_pure _
  have hrrm (x) : NoAlloc (readRemProg x) := (NoAlloc.of_read _).bind fun _ => .of_pure _
  have hwf (x) : NoAlloc (writeFullProg x) := (NoAlloc.of_read _).bind fun _ => .of_write _ _
  have hwo (x) : NoAlloc (writeOccProg x) := (NoAlloc.of_read _).bind fun _ => .of_write _ _
  have hwrs (x) : NoAlloc (writeRunStartProg x) := (NoAlloc.of_read _).bind fun _ => .of_write _ _
  have hwrm (x) : NoAlloc (writeRemProg x) := (NoAlloc.of_read _).bind fun _ => .of_write _ _
  refine NoAlloc.bind ?_ fun ⟨o, a, ℓ⟩ => NoAlloc.bind ?_ fun _ => ?_
  · refine NoAlloc.bind (NoAlloc.boundedWhile (fun _ => ?_) _ _) fun _ =>
      NoAlloc.bind (NoAlloc.boundedWhile (fun _ => ?_) _ _) fun _ => .of_pure _
    · exact (hrf _).bind fun _ => by split_ifs <;> exact .of_pure _
    · exact (hrf _).bind fun _ => by split_ifs <;> exact .of_pure _
  · simp only [scanClusterProg, pure_bind]
    refine NoAlloc.bind (NoAlloc.iterate (fun _ => (hro _).bind fun _ => .of_pure _) _ _) fun _ =>
      (hro _).bind fun _ => NoAlloc.bind ?_ fun _ => .of_pure _
    refine NoAlloc.iterate (fun _ => ?_) _ _
    simp only [scanLoopStep, scanStepTargetProg_eq, scanStepStopProg_eq, scanStepQueryProg_eq,
      pure_bind]
    exact ((hro _).bind fun _ => (hrrs _).bind fun _ =>
      (hrrm _).bind fun _ => .of_pure _).bind fun _ => .of_pure _
  · dsimp only [clusterDispatchProg]
    split_ifs
    · simp only [insertAfterScanProg, pure_bind]
      refine NoAlloc.bind ?_ fun _ => NoAlloc.bind ?_ fun _ => ?_
      · unfold insertClearOldProg
        simp only [pure_bind]
        split_ifs
        exacts [hwrs _, .of_pure _, .of_pure _]
      · exact NoAlloc.iterate (fun _ => (hrrs _).bind fun _ => (hrrm _).bind fun _ =>
          (hwrs _).bind fun _ => (hwrm _).bind fun _ => .of_pure _) _ _
      · unfold insertWriteNewProg
        simp only [pure_bind]
        exact (hwrs _).bind fun _ => (hwrm _).bind fun _ =>
          (hwo _).bind fun _ => (hwf _).bind fun _ => .of_pure _
    · dsimp only [deleteAfterScanProg]
      split_ifs
      · simp only [pure_bind]
        refine NoAlloc.bind ?_ fun _ => NoAlloc.bind ?_ fun _ => NoAlloc.bind ?_ fun _ =>
          NoAlloc.bind ?_ fun _ => .of_pure _
        · dsimp only [deleteHasMoreProg]
          split_ifs
          · exact (hrrs _).bind fun _ => by split_ifs <;> exact .of_pure _
          · exact .of_pure _
        · exact NoAlloc.iterate (fun _ => (hrrs _).bind fun _ => (hrrm _).bind fun _ =>
            (hwrs _).bind fun _ => (hwrm _).bind fun _ => .of_pure _) _ _
        · unfold deleteUpdateRunProg
          simp only [pure_bind]
          split_ifs
          exacts [hwo _, hwrs _, .of_pure _]
        · unfold deleteClearEndProg
          simp only [pure_bind]
          exact (hwf _).bind fun _ => (hwrs _).bind fun _ => hwrm _
      · exact .of_pure _
    · exact .of_pure _

private theorem runClient_congr_below {α : Type} {W F : ℕ} {p : Memory.Prog α}
    {s₁ s₂ : Memory.State} (hna : NoAlloc p)
    (hv : (Memory.spec W).ValidHistory s₂ ((Memory.spec W).clientHistory s₂ p))
    (hF : s₂.frontier = F) (heq : ∀ a < F, s₁.mem a = s₂.mem a) :
    (Memory.spec 0).clientResult s₁ p = (Memory.spec 0).clientResult s₂ p ∧
    memoryCost p s₁ = memoryCost p s₂ ∧
    ((Memory.spec 0).clientState s₁ p).frontier = s₁.frontier ∧
    (∀ a < F, ((Memory.spec 0).clientState s₁ p).mem a =
      ((Memory.spec 0).clientState s₂ p).mem a) ∧
    (∀ a, F ≤ a → ((Memory.spec 0).clientState s₁ p).mem a = s₁.mem a) := by
  induction hna generalizing s₁ s₂ with
  | pure _ => exact ⟨rfl, rfl, rfl, heq, fun _ _ => rfl⟩
  | read addr k _ ih =>
    have hval : s₁.mem addr = s₂.mem addr := heq addr (hF ▸ hv.1)
    change (Memory.spec 0).clientResult s₁ (k (s₁.mem addr)) =
        (Memory.spec 0).clientResult s₂ (k (s₂.mem addr)) ∧
      1 + memoryCost (k (s₁.mem addr)) s₁ = 1 + memoryCost (k (s₂.mem addr)) s₂ ∧
      ((Memory.spec 0).clientState s₁ (k (s₁.mem addr))).frontier = s₁.frontier ∧
      (∀ a < F, ((Memory.spec 0).clientState s₁ (k (s₁.mem addr))).mem a =
        ((Memory.spec 0).clientState s₂ (k (s₂.mem addr))).mem a) ∧
      (∀ a, F ≤ a → ((Memory.spec 0).clientState s₁ (k (s₁.mem addr))).mem a = s₁.mem a)
    rw [hval]
    obtain ⟨hr, hc, hfr, hlt_eq, hge_eq⟩ := ih (s₂.mem addr) hv.2 hF heq
    exact ⟨hr, congrArg (1 + ·) hc, hfr, hlt_eq, hge_eq⟩
  | write addr val k _ ih =>
    have hlt : addr < F := hF ▸ hv.1.1
    let s₁' : Memory.State := ⟨Function.update s₁.mem addr val, s₁.frontier⟩
    let s₂' : Memory.State := ⟨Function.update s₂.mem addr val, s₂.frontier⟩
    have heq' : ∀ a < F, s₁'.mem a = s₂'.mem a := fun a ha => by
      dsimp only [s₁', s₂']
      rcases eq_or_ne a addr with rfl | hne
      · simp only [Function.update_self]
      · simp only [Function.update_of_ne hne, heq a ha]
    obtain ⟨hr, hc, hfr, hlt_eq, hge_eq⟩ := ih () (s₁ := s₁') (s₂ := s₂') hv.2 hF heq'
    exact ⟨hr, congrArg (1 + ·) hc, hfr, hlt_eq, fun a ha =>
      (hge_eq a ha).trans (Function.update_of_ne (by omega) val s₁.mem)⟩

private def padState (F : ℕ) (s : Memory.State) : Memory.State :=
  ⟨fun a => if a < F then s.mem a else 0, F⟩

private def padWidth (F : ℕ) (d : ClusterInput) (s : Memory.State) : ℕ :=
  max (d.pBitMask + 1) (max ((d.pRemMask + 1) * d.f) (max F ((Finset.range F).sup s.mem) + 1))

private theorem writeWidthSafe_padWidth (F base w w₀ n k : ℕ)
    (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k)) (opTag : ℕ) (s : Memory.State) :
    let d := mkClusterInput base w w₀ n k q r opTag
    WriteWidthSafe (padWidth F d s) d :=
  ⟨by dsimp only [padWidth]; omega, by dsimp only [padWidth]; omega,
    Nat.sub_lt (Nat.two_pow_pos _) one_pos⟩

private theorem wellFormed_padState (F : ℕ) (d : ClusterInput) (s : Memory.State) :
    Memory.WellFormed (padWidth F d s) (padState F s) := by
  set W := padWidth F d s
  refine ⟨(show F < W by dsimp only [W, padWidth]; omega).trans Nat.lt_two_pow_self, fun a => ?_⟩
  dsimp only [padState]; split_ifs with ha
  · exact ((Finset.le_sup (f := s.mem) (Finset.mem_range.mpr ha)).trans_lt
      (by dsimp only [W, padWidth]; omega : _ < W)).trans Nat.lt_two_pow_self
  · exact Nat.two_pow_pos W

private theorem padState_mem_of_lt {F a : ℕ} (s : Memory.State) (ha : a < F) :
    (padState F s).mem a = s.mem a := by
  simp only [padState, ha, ↓reduceIte]

private theorem extractFilterState_padState (base w w₀ n k : ℕ) (s : Memory.State) :
    extractFilterState base w w₀ n k (padState (base + space w w₀ n k) s).mem =
      extractFilterState base w w₀ n k s.mem :=
  extractFilterState_congr fun _ _ hlt => padState_mem_of_lt s hlt

private theorem framedTriple_transfer_noAlloc {α : Type} {W base w w₀ n k c : ℕ}
    {p : Memory.Prog α} {s : Memory.State} {Q : α → Memory.State → Prop}
    (hna : NoAlloc p)
    (hft : Memory.FramedTriple W (padState (base + space w w₀ n k) s) p c
      (slotRegion base w w₀ n k) Q) :
    memoryCost p s ≤ c ∧
    SlotFrame base w w₀ n k s ((Memory.spec 0).clientState s p) ∧
    ∃ t', Q ((Memory.spec 0).clientResult s p) t' ∧
      extractFilterState base w w₀ n k ((Memory.spec 0).clientState s p).mem =
        extractFilterState base w w₀ n k t'.mem ∧
      (t' = padState (base + space w w₀ n k) s → (Memory.spec 0).clientState s p = s) := by
  let F := base + space w w₀ n k
  obtain ⟨hv, hcost_p, hmod_p, hQ_p⟩ := framedTriple_iff_realization.mp hft
  rw [clientState_width] at hmod_p hQ_p
  rw [clientResult_width] at hQ_p
  obtain ⟨hres_eq, hmc_eq, hfr_s', hlt_s', hge_s'⟩ :=
    runClient_congr_below hna hv rfl fun x hx => (padState_mem_of_lt s hx).symm
  refine ⟨hmc_eq.trans_le hcost_p, ⟨hfr_s', fun x hx => ?_⟩,
    (Memory.spec 0).clientState (padState F s) p, hres_eq.symm ▸ hQ_p,
    extractFilterState_congr fun x _ hx => hlt_s' x hx, fun hsp_eq => ?_⟩
  · rcases hx with hlo | hhi
    · have hxF : x < F := by wram_omega
      exact (hlt_s' x hxF).trans
        ((hmod_p.2 x hxF (by simp only [slotRegion, Set.mem_Ico]; omega)).trans
          (padState_mem_of_lt s hxF))
    · exact hge_s' x hhi
  · refine Memory.State.ext (funext fun x => ?_) hfr_s'
    by_cases hx : x < F
    · exact (hlt_s' x hx).trans
        ((congrFun (congrArg Memory.State.mem hsp_eq) x).trans (padState_mem_of_lt s hx))
    · exact hge_s' x (Nat.le_of_not_lt hx)

/-! ### 8.2 Framed triples for bit-packed accessors, cluster scan, and shift updates -/

section FramedSpecs

variable {W base w w₀ n k opTag : ℕ}
  {q o : Fin (2 ^ quotBits w₀ n)} {r : Fin (2 ^ remBits w₀ k)}

private theorem readBit_eq_toNat (arrBase b w : ℕ) (mem : ℕ → ℕ) (idx : ℕ) :
    let m := idx &&& (2 ^ b - 1)
    let p := slotPackShift b 1 w
    (mem (arrBase + (m >>> p)) >>> (m &&& (2 ^ p - 1))) &&& 1 =
      (extractBit arrBase b w mem (maskedSlot b idx)).toNat := by
  rw [← extractPacked_one_val_eq_toNat arrBase b w mem (maskedSlot b idx)]
  change _ = Cslib.Probability.getLimb 1 _ _
  dsimp only [Cslib.Probability.getLimb]; rw [mul_one]; rfl

private theorem framedTriple_readBit {arrBase b idx : ℕ} {s : Memory.State}
    (harr : arrBase + ((2 ^ b - 1) >>> slotPackShift b 1 w) < s.frontier) :
    let m := idx &&& (2 ^ b - 1)
    let p := slotPackShift b 1 w
    Memory.FramedTriple W s
      (Memory.read (arrBase + (m >>> p)) >>= fun wVal =>
        pure ((wVal >>> (m &&& (2 ^ p - 1))) &&& 1))
      1 ∅ fun v t => v = (extractBit arrBase b w s.mem (maskedSlot b idx)).toNat ∧ t = s :=
  Memory.FramedTriple.read_bind (c := 0) (masked_addr_lt harr)
    (Memory.FramedTriple.pure ⟨readBit_eq_toNat arrBase b w s.mem idx, rfl⟩)

private theorem framedTriple_readFull_mk {idx : ℕ} {s : Memory.State}
    (hfront : base + space w w₀ n k ≤ s.frontier) :
    Memory.FramedTriple W s
      (readFullProg (mkClusterInput base w w₀ n k q r opTag, idx)) 1 ∅ fun v t =>
        v = ((extractFilterState base w w₀ n k s.mem).isFull
          (maskedSlot (quotBits w₀ n) idx)).toNat ∧ t = s :=
  framedTriple_readBit (mkClusterInput_slotAddr_lt hfront q r opTag).1

private theorem framedTriple_readOcc_mk {idx : ℕ} {s : Memory.State}
    (hfront : base + space w w₀ n k ≤ s.frontier) :
    Memory.FramedTriple W s
      (readOccProg (mkClusterInput base w w₀ n k q r opTag, idx)) 1 ∅ fun v t =>
        v = ((extractFilterState base w w₀ n k s.mem).isOcc
          (maskedSlot (quotBits w₀ n) idx)).toNat ∧ t = s :=
  framedTriple_readBit (mkClusterInput_slotAddr_lt hfront q r opTag).2.1

private theorem framedTriple_readRunStart_mk {idx : ℕ} {s : Memory.State}
    (hfront : base + space w w₀ n k ≤ s.frontier) :
    Memory.FramedTriple W s
      (readRunStartProg (mkClusterInput base w w₀ n k q r opTag, idx)) 1 ∅ fun v t =>
        v = ((extractFilterState base w w₀ n k s.mem).isRunStart
          (maskedSlot (quotBits w₀ n) idx)).toNat ∧ t = s :=
  framedTriple_readBit (mkClusterInput_slotAddr_lt hfront q r opTag).2.2.1

private theorem framedTriple_readRem_mk {idx : ℕ} {s : Memory.State}
    (hfront : base + space w w₀ n k ≤ s.frontier) :
    Memory.FramedTriple W s
      (readRemProg (mkClusterInput base w w₀ n k q r opTag, idx)) 1 ∅ fun v t =>
        v = ((extractFilterState base w w₀ n k s.mem).remAt
          (maskedSlot (quotBits w₀ n) idx)).val ∧ t = s :=
  Memory.FramedTriple.read_bind (c := 0)
    (masked_addr_lt (mkClusterInput_slotAddr_lt hfront q r opTag).2.2.2)
    (Memory.FramedTriple.pure ⟨rfl, rfl⟩)

private theorem fits_xor_field {W f oldWord sh mask val : ℕ}
    (hold : oldWord < 2 ^ W) (hmask : mask < 2 ^ f) (hval : val < 2 ^ f)
    (hsh : sh + f ≤ W) :
    Fits W (oldWord ^^^ ((((oldWord >>> sh) &&& mask) ^^^ val) <<< sh)) := by
  have hdelta : ((oldWord >>> sh) &&& mask) ^^^ val < 2 ^ f :=
    Nat.xor_lt_two_pow (Nat.and_le_right.trans_lt hmask) hval
  have hshift : (((oldWord >>> sh) &&& mask) ^^^ val) <<< sh < 2 ^ W := by
    rw [Nat.shiftLeft_eq]
    exact (Nat.mul_lt_mul_of_pos_right hdelta (Nat.two_pow_pos sh)).trans_le
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.xor_lt_two_pow hold hshift

private theorem framedTriple_writeBit_mk {arrBase idx : ℕ} {bval : Bool} {s : Memory.State}
    (hwf : Memory.WellFormed W s)
    (hpMask : 2 ^ slotPackShift (quotBits w₀ n) 1 w - 1 < W)
    (hlo : fullBase base w w₀ n ≤ arrBase)
    (hhi : arrBase + packedWords (quotBits w₀ n) 1 w ≤ base + space w w₀ n k)
    (hfront : base + space w w₀ n k ≤ s.frontier) :
    let i := idx &&& (2 ^ quotBits w₀ n - 1)
    let addr := arrBase + (i >>> slotPackShift (quotBits w₀ n) 1 w)
    let sh := i &&& (2 ^ slotPackShift (quotBits w₀ n) 1 w - 1)
    Memory.FramedTriple W s
      (Memory.read addr >>= fun oldWord =>
        Memory.write addr (oldWord ^^^ ((((oldWord >>> sh) &&& 1) ^^^ bval.toNat) <<< sh)))
      2 (slotRegion base w w₀ n k) fun _ t =>
        t.frontier = s.frontier ∧
        t.mem = writeBitMem arrBase (quotBits w₀ n) w s.mem
          (maskedSlot (quotBits w₀ n) idx) bval := by
  have hi_pw : (idx &&& (2 ^ quotBits w₀ n - 1)) >>> slotPackShift (quotBits w₀ n) 1 w <
      packedWords (quotBits w₀ n) 1 w :=
    shiftRight_lt_packedWords (quotBits w₀ n) 1 w (maskedSlot (quotBits w₀ n) idx)
  have haddr_lt : arrBase + ((idx &&& (2 ^ quotBits w₀ n - 1)) >>>
      slotPackShift (quotBits w₀ n) 1 w) < s.frontier := by omega
  have haddr_mem : arrBase + ((idx &&& (2 ^ quotBits w₀ n - 1)) >>>
      slotPackShift (quotBits w₀ n) 1 w) ∈ slotRegion base w w₀ n k :=
    ⟨Nat.le_add_right_of_le hlo, by omega⟩
  have hsh_lt : ((idx &&& (2 ^ quotBits w₀ n - 1)) &&&
      (2 ^ slotPackShift (quotBits w₀ n) 1 w - 1)) < W :=
    Nat.and_le_right.trans_lt hpMask
  have hfit := fits_xor_field (W := W) (f := 1)
    (sh := (idx &&& (2 ^ quotBits w₀ n - 1)) &&& (2 ^ slotPackShift (quotBits w₀ n) 1 w - 1))
    (mask := 1) (val := bval.toNat)
    (hwf.mem_fits
      (arrBase + ((idx &&& (2 ^ quotBits w₀ n - 1)) >>> slotPackShift (quotBits w₀ n) 1 w)))
    (by decide) (toNat_lt_two bval) (Nat.succ_le_of_lt hsh_lt)
  exact Memory.FramedTriple.read_bind (c := 1) haddr_lt
    (Memory.FramedTriple.write haddr_lt hfit haddr_mem
      ⟨rfl, by dsimp only [writeBitMem, writePackedMem, maskedSlot]; simp only [mul_one]; rfl⟩)

private theorem framedTriple_writeFull_mk {idx : ℕ} {bval : Bool} {s : Memory.State}
    (hws : WriteWidthSafe W (mkClusterInput base w w₀ n k q r opTag))
    (hwf : Memory.WellFormed W s) (hfront : base + space w w₀ n k ≤ s.frontier) :
    Memory.FramedTriple W s
      (writeFullProg (mkClusterInput base w w₀ n k q r opTag, (idx, bval.toNat)))
      2 (slotRegion base w w₀ n k) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed W t ∧
        extractFilterState base w w₀ n k t.mem =
          (extractFilterState base w w₀ n k s.mem).setFull
            (maskedSlot (quotBits w₀ n) idx) bval :=
  ((framedTriple_writeBit_mk (arrBase := fullBase base w w₀ n) hwf hws.pBitMask_lt le_rfl
    (by wram_omega) hfront).wellFormed hwf).mono le_rfl fun _ _ ⟨⟨hfr, hm⟩, hwf'⟩ =>
      ⟨hfr, hwf', hm ▸ extractFilterState_writeFull base w w₀ n k s.mem _ bval⟩

private theorem framedTriple_writeOcc_mk {idx : ℕ} {bval : Bool} {s : Memory.State}
    (hws : WriteWidthSafe W (mkClusterInput base w w₀ n k q r opTag))
    (hwf : Memory.WellFormed W s) (hfront : base + space w w₀ n k ≤ s.frontier) :
    Memory.FramedTriple W s
      (writeOccProg (mkClusterInput base w w₀ n k q r opTag, (idx, bval.toNat)))
      2 (slotRegion base w w₀ n k) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed W t ∧
        extractFilterState base w w₀ n k t.mem =
          (extractFilterState base w w₀ n k s.mem).setOcc
            (maskedSlot (quotBits w₀ n) idx) bval :=
  ((framedTriple_writeBit_mk (arrBase := occBase base w w₀ n) hwf hws.pBitMask_lt
    (by wram_omega) (by wram_omega) hfront).wellFormed hwf).mono le_rfl
      fun _ _ ⟨⟨hfr, hm⟩, hwf'⟩ =>
        ⟨hfr, hwf', hm ▸ extractFilterState_writeOcc base w w₀ n k s.mem _ bval⟩

private theorem framedTriple_writeRunStart_mk {idx : ℕ} {bval : Bool} {s : Memory.State}
    (hws : WriteWidthSafe W (mkClusterInput base w w₀ n k q r opTag))
    (hwf : Memory.WellFormed W s) (hfront : base + space w w₀ n k ≤ s.frontier) :
    Memory.FramedTriple W s
      (writeRunStartProg (mkClusterInput base w w₀ n k q r opTag, (idx, bval.toNat)))
      2 (slotRegion base w w₀ n k) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed W t ∧
        extractFilterState base w w₀ n k t.mem =
          (extractFilterState base w w₀ n k s.mem).setRunStart
            (maskedSlot (quotBits w₀ n) idx) bval :=
  ((framedTriple_writeBit_mk (arrBase := runBase base w w₀ n) hwf hws.pBitMask_lt
    (by wram_omega) (by wram_omega) hfront).wellFormed hwf).mono le_rfl
      fun _ _ ⟨⟨hfr, hm⟩, hwf'⟩ =>
        ⟨hfr, hwf', hm ▸ extractFilterState_writeRunStart base w w₀ n k s.mem _ bval⟩

private theorem framedTriple_writeRem_mk {idx : ℕ} {r' : Fin (2 ^ remBits w₀ k)}
    {s : Memory.State} (hws : WriteWidthSafe W (mkClusterInput base w w₀ n k q r opTag))
    (hwf : Memory.WellFormed W s) (hfront : base + space w w₀ n k ≤ s.frontier) :
    Memory.FramedTriple W s
      (writeRemProg (mkClusterInput base w w₀ n k q r opTag, (idx, r'.val)))
      2 (slotRegion base w w₀ n k) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed W t ∧
        extractFilterState base w w₀ n k t.mem =
          (extractFilterState base w w₀ n k s.mem).setRem
            (maskedSlot (quotBits w₀ n) idx) r' := by
  let d := mkClusterInput base w w₀ n k q r opTag
  have hi_pw : (idx &&& d.slotMask) >>> d.pRem <
      packedWords (quotBits w₀ n) (remBits w₀ k) w :=
    shiftRight_lt_packedWords (quotBits w₀ n) (remBits w₀ k) w (maskedSlot (quotBits w₀ n) idx)
  have hremEnd := remBase_add_packedWords_eq base w w₀ n k
  have hlo : fullBase base w w₀ n ≤ d.remBase := by
    change fullBase base w w₀ n ≤ remBase base w w₀ n; wram_omega
  have hhi : d.remBase + packedWords (quotBits w₀ n) (remBits w₀ k) w ≤ base + space w w₀ n k :=
    hremEnd.le
  have haddr_lt : d.remBase + ((idx &&& d.slotMask) >>> d.pRem) < s.frontier := by omega
  have haddr_mem : d.remBase + ((idx &&& d.slotMask) >>> d.pRem) ∈ slotRegion base w w₀ n k :=
    ⟨Nat.le_add_right_of_le hlo, by omega⟩
  have hfit := fits_xor_field (W := W) (f := d.f)
    (sh := ((idx &&& d.slotMask) &&& d.pRemMask) * d.f) (mask := d.fMask) (val := r'.val)
    (hwf.mem_fits (d.remBase + ((idx &&& d.slotMask) >>> d.pRem)))
    hws.fMask_lt_f r'.isLt (rem_sh_add_le (idx &&& d.slotMask) hws.remPack_le)
  have hraw : Memory.FramedTriple W s (writeRemProg (d, (idx, r'.val))) 2
      (slotRegion base w w₀ n k) fun _ t =>
        t.frontier = s.frontier ∧
        t.mem = writePackedMem (remBase base w w₀ n) (quotBits w₀ n) (remBits w₀ k) w s.mem
          (maskedSlot (quotBits w₀ n) idx) r'.val :=
    Memory.FramedTriple.read_bind (c := 1) haddr_lt
      (Memory.FramedTriple.write haddr_lt hfit haddr_mem ⟨rfl, rfl⟩)
  exact (hraw.wellFormed hwf).mono le_rfl fun _ _ ⟨⟨hfr, hm⟩, hwf'⟩ =>
    ⟨hfr, hwf', hm ▸ extractFilterState_writeRem base w w₀ n k s.mem _ r'⟩

private theorem framedTriple_countWhile {δ : Type} {N fuel rem₀ : ℕ}
    (body : δ × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)) (d : δ) (s : Memory.State)
    (stop : ℕ → Prop) [DecidablePred stop]
    (hrem₀ : rem₀ ≤ N) (hfuel : rem₀ ≤ fuel)
    (hstep : ∀ cnt rem, Memory.FramedTriple W s (body (d, (cnt, rem))) 1 ∅ fun res t =>
      t = s ∧ res = if stop cnt then (cnt, 0) else (cnt + 1, rem - 1)) :
    Memory.FramedTriple W s
      (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) body d fuel (0, rem₀))
      (((Memory.spec 0).clientResult s
        (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) body d fuel (0, rem₀))).1 + 1) ∅
      fun res t =>
        res = (Memory.spec 0).clientResult s
          (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) body d fuel (0, rem₀)) ∧ t = s := by
  have hpot := boundedWhile_potential_spec
    (fun _ (st : ℕ × ℕ) => 0 < st.2) body (fun _ _ _ => True) W d 0
    (fun st t => t = s ∧ st.1 + st.2 ≤ N)
    (fun st _ => st.2)
    (fun st _ => N + 1 - (st.1 + if st.2 = 0 then 1 else 0))
    ∅
    (fun ⟨_, rem⟩ _ _ hr => by omega)
    (fun ⟨cnt, rem⟩ t ⟨ht, hle⟩ hg => by
      subst t
      obtain ⟨hv, hc, hm, ht', hres'⟩ := framedTriple_iff_realization.mp (hstep cnt rem)
      refine ⟨trivial, hv, ?_, hm, ⟨ht', ?_⟩, ?_⟩
      all_goals (rw [hres']; split_ifs <;> omega))
    fuel (0, rem₀) s ⟨rfl, by omega⟩ hfuel
  obtain ⟨_, hv, hstop, ⟨ht_end, hle_end⟩, hm, hcost⟩ := hpot
  set res := (Memory.spec 0).clientResult s
    (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) body d fuel (0, rem₀))
  have hr2 : res.2 = 0 := by omega
  have hmc : memoryCost (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) body d fuel (0, rem₀)) s ≤
      res.1 + 1 := by
    rw [hr2] at hcost hle_end
    split_ifs at hcost <;> omega
  exact framedTriple_iff_realization.mpr ⟨hv, hmc, hm, rfl, ht_end⟩

private theorem framedTriple_findCluster_mk {s : Memory.State}
    (hfront : base + space w w₀ n k ≤ s.frontier) :
    let d := mkClusterInput base w w₀ n k q r opTag
    let ext := (Memory.spec 0).clientResult s (findClusterProg d)
    Memory.FramedTriple W s (findClusterProg d) (ext.2.2 + 2) ∅
      fun res t => res = ext ∧ t = s := by
  let d := mkClusterInput base w w₀ n k q r opTag
  set br := (Memory.spec 0).clientResult s (backLenProg d)
  set fr := (Memory.spec 0).clientResult s (fwdLenProg (d, br.1))
  have hb : Memory.FramedTriple W s (backLenProg d) (br.1 + 1) ∅ fun res t => res = br ∧ t = s :=
    framedTriple_countWhile (N := d.slotCap) backLenStep d s
      (fun cnt => ((extractFilterState base w w₀ n k s.mem).isFull
        (maskedSlot (quotBits w₀ n) (d.qVal + d.slotCap - (cnt + 1)))).toNat = 0)
      le_rfl le_rfl fun cnt rem => by
        rw [backLenStep_eq]
        refine (framedTriple_readFull_mk (W := W) (q := q) (r := r) (opTag := opTag)
          (idx := d.qVal + d.slotCap - (cnt + 1)) hfront).call_eq (c₂ := 0) subset_rfl ?_
        split_ifs <;> exact Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl⟩
  have hf : Memory.FramedTriple W s (fwdLenProg (d, br.1)) (fr.1 + 1) ∅
      fun res t => res = fr ∧ t = s :=
    framedTriple_countWhile (N := d.slotCap) fwdLenStep d s
      (fun cnt => ((extractFilterState base w w₀ n k s.mem).isFull
        (maskedSlot (quotBits w₀ n) (d.qVal + cnt))).toNat = 0)
      (Nat.sub_le _ _) (Nat.sub_le _ _) fun cnt rem => by
        change Memory.FramedTriple W s (readFullProg (d, d.qVal + cnt) >>= _) 1 ∅ _
        refine (framedTriple_readFull_mk (W := W) (q := q) (r := r) (opTag := opTag)
          (idx := d.qVal + cnt) hfront).call_eq (c₂ := 0) subset_rfl ?_
        split_ifs <;> exact Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl⟩
  have hext : (Memory.spec 0).clientResult s (findClusterProg d) =
      ((d.qVal + d.slotCap - br.1) &&& d.slotMask, (br.1, br.1 + fr.1)) := by
    unfold findClusterProg
    rw [clientResult_bind, clientState_backLen, clientResult_bind, clientResult_pure]
  have hcost : br.1 + 1 + (fr.1 + 1) ≤
      ((Memory.spec 0).clientResult s (findClusterProg d)).2.2 + 2 := by
    rw [hext]
    dsimp only
    omega
  refine (?_ : Memory.FramedTriple W s (findClusterProg d) (br.1 + 1 + (fr.1 + 1)) ∅
    fun res t => res = (Memory.spec 0).clientResult s (findClusterProg d) ∧ t = s).mono
      hcost fun _ _ => id
  unfold findClusterProg
  exact hb.call_eq (c₂ := fr.1 + 1) subset_rfl
    (hf.call_eq (c₂ := 0) subset_rfl
      (Memory.FramedTriple.pure (c := 0) ⟨hext.symm, rfl⟩))

private theorem clientResult_findCluster_probe_mk (s : Memory.State) :
    let d := mkClusterInput base w w₀ n k q r opTag
    let ext := (Memory.spec 0).clientResult s (findClusterProg d)
    ∃ o : Fin (2 ^ quotBits w₀ n),
      ext = (o.val, (ext.2.1, ext.2.2)) ∧
      ext.2.1 ≤ ext.2.2 ∧
      probeSlot (quotBits w₀ n) o ext.2.1 = q := by
  let d := mkClusterInput base w w₀ n k q r opTag
  set br := (Memory.spec 0).clientResult s (backLenProg d)
  set fr := (Memory.spec 0).clientResult s (fwdLenProg (d, br.1))
  have hbr : br.1 ≤ 2 ^ quotBits w₀ n := clientResult_backLen_fst_le s d
  have hext : (Memory.spec 0).clientResult s (findClusterProg d) =
      ((q.val + 2 ^ quotBits w₀ n - br.1) &&& (2 ^ quotBits w₀ n - 1), (br.1, br.1 + fr.1)) := by
    unfold findClusterProg
    rw [clientResult_bind, clientState_backLen, clientResult_bind, clientResult_pure]; rfl
  refine ⟨backSlot (quotBits w₀ n) q br.1, ?_, ?_, ?_⟩
  · rw [hext, add_sub_and_eq_backSlot_val q hbr]
  · rw [hext]; exact Nat.le_add_right _ _
  · rw [show ((Memory.spec 0).clientResult s (findClusterProg d)).2.1 = br.1 by rw [hext]]
    simpa using probeSlot_backSlot_add q br.1 0

private theorem boundedWhile_snd_zero {δ : Type}
    (body : δ × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)) (d : δ) (n cnt : ℕ) :
    boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) body d n (cnt, 0) = pure (cnt, 0) := by
  cases n <;> simp [boundedWhile]

private theorem clientResult_countWhile {δ : Type}
    (body : δ × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)) (d : δ) (s : Memory.State) (full : ℕ → Bool)
    {a : ℕ} (hstate : ∀ x, (Memory.spec 0).clientState s (body (d, x)) = s)
    (hresult : ∀ cnt ≤ a, ∀ rem, (Memory.spec 0).clientResult s (body (d, (cnt, rem))) =
      if (full cnt).toNat = 0 then (cnt, 0) else (cnt + 1, rem - 1))
    (hfull : ∀ c < a, full c = true) (hempty : full a = false) :
    ∀ fuel cnt rem, cnt ≤ a → a - cnt < fuel → a - cnt < rem →
      (Memory.spec 0).clientResult s
        (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) body d fuel (cnt, rem)) = (a, 0) := by
  intro fuel cnt rem hcnt hfuel hrem
  induction fuel generalizing cnt rem with
  | zero => omega
  | succ fuel ih =>
    have hg : 0 < rem := by omega
    simp only [boundedWhile, hg, ↓reduceIte]
    rw [clientResult_bind, hstate, hresult cnt hcnt]
    rcases lt_or_eq_of_le hcnt with hlt | rfl
    · rw [hfull cnt hlt]
      simp only [Bool.toNat_true, one_ne_zero, ↓reduceIte]
      exact ih (cnt + 1) (rem - 1) (by omega) (by omega) (by omega)
    · rw [hempty]
      simp only [Bool.toNat_false, ↓reduceIte, boundedWhile_snd_zero, clientResult_pure]

private theorem clientResult_findCluster_mk {U : ℕ} {S : Finset (Fin U)}
    {quot : Fin U → Fin (2 ^ quotBits w₀ n)} {rem : Fin U → Fin (2 ^ remBits w₀ k)}
    (s : Memory.State)
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    (Memory.spec 0).clientResult s
      (findClusterProg (mkClusterInput base w w₀ n k q r opTag)) =
      ((hinv.clusterStart hS_lt q).val, (hinv.backLen hS_lt q, hinv.clusterLen hS_lt q)) := by
  let d := mkClusterInput base w w₀ n k q r opTag
  let st := extractFilterState base w w₀ n k s.mem
  have ha_le : hinv.backLen hS_lt q ≤ #S := hinv.backLen_le_card hS_lt q
  have ht_le : hinv.fwdLen hS_lt q ≤ #S - hinv.backLen hS_lt q := hinv.fwdLen_le_sub hS_lt q
  have hback : (Memory.spec 0).clientResult s (backLenProg d) = (hinv.backLen hS_lt q, 0) :=
    clientResult_countWhile backLenStep d s
      (fun c => st.isFull (backSlot (quotBits w₀ n) q (c + 1)))
      (fun _ => clientState_backLenStep _ _)
      (fun cnt _ _ => by
        rw [clientResult_backLenStep, show d.qVal = q.val from rfl,
          show d.slotCap = 2 ^ quotBits w₀ n from rfl,
          show (Memory.spec 0).clientResult s (readFullProg (d, q.val + 2 ^ quotBits w₀ n -
            (cnt + 1))) = (st.isFull (maskedSlot (quotBits w₀ n)
              (q.val + 2 ^ quotBits w₀ n - (cnt + 1)))).toNat from readBit_eq_toNat _ _ _ _ _,
          maskedSlot_backSlot q (a := cnt + 1) (by omega)])
      (fun c _ => hinv.isFull_backSlot_of_le_backLen hS_lt q (by omega) (by omega))
      (hinv.isFull_backSlot_succ_backLen hS_lt q)
      (2 ^ quotBits w₀ n) 0 (2 ^ quotBits w₀ n) (Nat.zero_le _) (by omega) (by omega)
  have hfwd : (Memory.spec 0).clientResult s (fwdLenProg (d, hinv.backLen hS_lt q)) =
      (hinv.fwdLen hS_lt q, 0) :=
    clientResult_countWhile fwdLenStep d s
      (fun c => st.isFull (probeSlot (quotBits w₀ n) q c))
      (fun _ => clientState_fwdLenStep _ _)
      (fun cnt _ _ => by
        rw [clientResult_fwdLenStep, show d.qVal = q.val from rfl,
          show (Memory.spec 0).clientResult s (readFullProg (d, q.val + cnt)) =
            (st.isFull (maskedSlot (quotBits w₀ n) (q.val + cnt))).toNat from
              readBit_eq_toNat _ _ _ _ _,
          maskedSlot_probeSlot q cnt])
      (fun _ hc => hinv.isFull_probeSlot_of_lt_fwdLen hS_lt q hc)
      (hinv.isFull_probeSlot_fwdLen hS_lt q)
      (2 ^ quotBits w₀ n) 0 (2 ^ quotBits w₀ n - hinv.backLen hS_lt q)
      (Nat.zero_le _) (by omega) (by omega)
  unfold findClusterProg
  rw [clientResult_bind, clientState_backLen, hback, clientResult_bind, hfwd, clientResult_pure]
  simp only [mkClusterInput, add_sub_and_eq_backSlot_val q (ha_le.trans hS_lt.le)]
  rfl

private theorem calcRunStart_succ {b f : ℕ} (st : FilterState b f) (o : Fin (2 ^ b)) (a m : ℕ) :
    calcRunStart st o a (m + 1) =
      calcRunStart st o a m + (decide (runsBefore st o (m + 1) ≤ occBefore st o a)).toNat := by
  simp only [calcRunStart, List.range_succ, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil]
  cases decide (runsBefore st o (m + 1) ≤ occBefore st o a) <;> rfl

private theorem calcTargetSlot_succ {b f : ℕ} (st : FilterState b f) (o : Fin (2 ^ b)) (a m : ℕ)
    (r : Fin (2 ^ f)) :
    calcTargetSlot st o a (m + 1) r =
      calcTargetSlot st o a m r +
        (decide (runsBefore st o (m + 1) ≤ occBefore st o a) ||
          (decide (runsBefore st o (m + 1) ≤ occBefore st o (a + 1)) &&
            decide (st.remAt (probeSlot b o m) < r))).toNat := by
  simp only [calcTargetSlot, List.range_succ, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil, Bool.decide_or, Bool.decide_and]
  cases (decide (runsBefore st o (m + 1) ≤ occBefore st o a) ||
    (decide (runsBefore st o (m + 1) ≤ occBefore st o (a + 1)) &&
      decide (st.remAt (probeSlot b o m) < r))) <;> rfl

private theorem calcDeleteStopPrefix_succ {b f : ℕ} (st : FilterState b f) (o : Fin (2 ^ b))
    (a ℓ : ℕ) {m : ℕ} (hm : m < ℓ) :
    let e := calcDeleteStopPrefix st o a ℓ m
    let cond :=
      decide (e = ℓ) && decide (a < m) && decide (occBefore st o m < runsBefore st o (m + 1))
    calcDeleteStopPrefix st o a ℓ (m + 1) = if cond then m else e := by
  let P : ℕ → Bool := fun k => decide (a < k ∧ occBefore st o k < runsBefore st o (k + 1))
  have hcond_P : (decide (a < m) && decide (occBefore st o m < runsBefore st o (m + 1))) = P m := by
    simp [P, Bool.decide_and]
  change ((List.range (m + 1)).filter P).head?.getD ℓ =
    if (decide (((List.range m).filter P).head?.getD ℓ = ℓ) &&
      decide (a < m) && decide (occBefore st o m < runsBefore st o (m + 1))) = true then m
    else ((List.range m).filter P).head?.getD ℓ
  rw [Bool.and_assoc, hcond_P, List.range_succ, List.filter_append]
  cases hL : List.filter P (List.range m) with
  | nil =>
    simp only [List.nil_append, List.head?_nil, Option.getD_none, decide_true, Bool.true_and,
      List.filter_cons, List.filter_nil]
    cases P m <;> rfl
  | cons x _ =>
    have hx_mem : x ∈ List.filter P (List.range m) := by simp [hL]
    have hx_lt : x < m := List.mem_range.mp (List.mem_of_mem_filter hx_mem)
    simp [show x ≠ ℓ by omega]

private theorem queryAnyPrefix_succ {b f : ℕ} (st : FilterState b f) (o : Fin (2 ^ b)) (a m : ℕ)
    (r : Fin (2 ^ f)) :
    queryAnyPrefix st o a (m + 1) r =
      (queryAnyPrefix st o a m r ||
        (decide (occBefore st o a < runsBefore st o (m + 1)) &&
          decide (runsBefore st o (m + 1) ≤ occBefore st o (a + 1)) &&
          decide (st.remAt (probeSlot b o m) = r))) := by
  simp [queryAnyPrefix, List.range_succ, List.any_append, Bool.decide_and, Bool.and_assoc]

private theorem ite_or_and_toNat {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (x : ℕ) :
    (if P ∨ Q ∧ R then x + 1 else x) = x + (decide P || (decide Q && decide R)).toNat := by
  by_cases h1 : P <;> by_cases h2 : Q <;> by_cases h3 : R <;> simp [h1, h2, h3]

private theorem ite_and3_toNat {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (b : Bool) :
    (if (P ∧ Q) ∧ R then 1 else b.toNat) = (b || (decide P && decide Q && decide R)).toNat := by
  cases b <;> by_cases h1 : P <;> by_cases h2 : Q <;> by_cases h3 : R <;> simp [h1, h2, h3]

private theorem framedTriple_scanLoop_mk {a ℓ : ℕ} {s : Memory.State}
    (hfront : base + space w w₀ n k ≤ s.frontier) :
    let d := mkClusterInput base w w₀ n k q r opTag
    let st := extractFilterState base w w₀ n k s.mem
    let env : ScanEnv := ⟨d, o.val, a, ℓ, occBefore st o a, occBefore st o (a + 1)⟩
    Memory.FramedTriple W s (scanLoopProg env) (3 * ℓ) ∅ fun res t =>
      res = ⟨ℓ, runsBefore st o ℓ, occBefore st o ℓ, calcRunStart st o a ℓ,
        calcTargetSlot st o a ℓ r, calcDeleteStop st o a ℓ,
        (queryAnyPrefix st o a ℓ r).toNat⟩ ∧ t = s := by
  intro d st env
  let snap (i : ℕ) : ScanState :=
    ⟨i, runsBefore st o i, occBefore st o i, calcRunStart st o a i, calcTargetSlot st o a i r,
      calcDeleteStopPrefix st o a ℓ i, (queryAnyPrefix st o a i r).toNat⟩
  refine (Memory.FramedTriple.iterate
    (body := scanLoopStep) (safe := fun _ _ _ => True)
    (d := env) (n := ℓ) (a₀ := ⟨0, 0, 0, 0, 0, ℓ, 0⟩) (c := 3) (S := ∅)
    (fun i m t => t = s ∧ m = snap i)
    ⟨rfl, by simp [snap, calcDeleteStopPrefix, queryAnyPrefix, calcRunStart, calcTargetSlot,
      runsBefore, occBefore]⟩
    (fun i hi m t ⟨ht, hm⟩ _ => ⟨trivial, by
      subst t
      subst m
      have hrOcc := framedTriple_readOcc_mk (W := W) (q := q) (r := r) (opTag := opTag)
        (idx := o.val + i) hfront
      have hrRun := framedTriple_readRunStart_mk (W := W) (q := q) (r := r) (opTag := opTag)
        (idx := o.val + i) hfront
      have hrRem := framedTriple_readRem_mk (W := W) (q := q) (r := r) (opTag := opTag)
        (idx := o.val + i) hfront
      let p_i := probeSlot (quotBits w₀ n) o i
      have hrds : Memory.FramedTriple W s (scanStepReadsProg (env, snap i)) 3 ∅ fun rds t =>
          rds = ⟨(st.isOcc p_i).toNat, (st.isRunStart p_i).toNat, (st.remAt p_i).val⟩ ∧ t = s := by
        unfold scanStepReadsProg
        dsimp only [env, snap]
        simp only [pure_bind, maskedSlot_probeSlot o i] at hrOcc hrRun hrRem ⊢
        framed_triple
      simp only [scanLoopStep, scanStepTargetProg_eq, scanStepStopProg_eq, scanStepQueryProg_eq,
        pure_bind]
      refine hrds.call_eq (c₂ := 0) subset_rfl (Memory.FramedTriple.pure (c := 0) ⟨rfl, ?_⟩)
      have hruns : runsBefore st o i + (st.isRunStart p_i).toNat = runsBefore st o (i + 1) := by
        dsimp only [p_i]
        rw [runsBefore_succ]
        cases st.isRunStart _ <;> simp
      have hocc : occBefore st o i + (st.isOcc p_i).toNat = occBefore st o (i + 1) := by
        dsimp only [p_i]
        rw [occBefore_succ]
        cases st.isOcc _ <;> simp
      dsimp only [env, snap]
      simp only [hruns, hocc, show d.rVal = r.val from rfl]
      ext
      iterate 3 rfl
      · rw [calcRunStart_succ]
        split_ifs <;> simp [*]
      · rw [calcTargetSlot_succ]
        exact ite_or_and_toNat (calcTargetSlot st o a i r)
      · rw [calcDeleteStopPrefix_succ st o a ℓ hi]
        split_ifs <;> simp_all
      · rw [queryAnyPrefix_succ]
        simp only [← Fin.ext_iff]
        exact ite_and3_toNat (queryAnyPrefix st o a i r)⟩)
    fun _ _ ⟨ht, hm⟩ _ => ⟨hm, ht⟩).2

private theorem framedTriple_scanCluster_mk {a ℓ : ℕ} {s : Memory.State}
    (ha : a ≤ ℓ) (hq : probeSlot (quotBits w₀ n) o a = q)
    (hfront : base + space w w₀ n k ≤ s.frontier) :
    let d := mkClusterInput base w w₀ n k q r opTag
    let st := extractFilterState base w w₀ n k s.mem
    Memory.FramedTriple W s (scanClusterProg (d, (o.val, (a, ℓ)))) (4 * ℓ + 1) ∅ fun res t =>
      res = ⟨(st.isOcc q).toNat, calcRunStart st o a ℓ, calcTargetSlot st o a ℓ r,
        calcDeleteStop st o a ℓ, (queryAnyPrefix st o a ℓ r).toNat⟩ ∧ t = s := by
  let d := mkClusterInput base w w₀ n k q r opTag
  let st := extractFilterState base w w₀ n k s.mem
  have hocc : Memory.FramedTriple W s (occBeforeProg (d, (o.val, a))) a ∅ fun res t =>
      res = (a, occBefore st o a) ∧ t = s :=
    ((Memory.FramedTriple.iterate
      (body := occBeforeStep) (safe := fun _ _ _ => True)
      (d := (d, o.val)) (n := a) (a₀ := (0, 0)) (c := 1) (S := ∅)
      (fun m cur t => t = s ∧ cur = (m, occBefore st o m)) ⟨rfl, rfl⟩
      (fun m _ cur t ⟨ht, hcur⟩ _ => ⟨trivial, by
        subst t; subst cur
        change Memory.FramedTriple W s (readOccProg (d, o.val + m) >>= _) 1 ∅ _
        refine (framedTriple_readOcc_mk (W := W) (q := q) (r := r) (opTag := opTag)
          (idx := o.val + m) hfront).call_eq (c₂ := 0) subset_rfl
          (Memory.FramedTriple.pure (c := 0) ⟨rfl, ?_⟩)
        rw [maskedSlot_probeSlot o m, occBefore_succ]
        cases st.isOcc (probeSlot (quotBits w₀ n) o m) <;> simp⟩)
      fun _ _ ⟨ht, hcur⟩ _ => ⟨hcur, ht⟩).2).mono (Nat.one_mul a).le fun _ _ => id
  have hoccQ := framedTriple_readOcc_mk (W := W) (q := q) (r := r) (opTag := opTag)
    (idx := d.qVal) hfront
  rw [show d.qVal = q.val from rfl, maskedSlot_fin q] at hoccQ
  have hocc_a1 : occBefore st o a + (st.isOcc q).toNat = occBefore st o (a + 1) := by
    rw [occBefore_succ, hq]; cases st.isOcc q <;> rfl
  have hloop := framedTriple_scanLoop_mk (W := W) (q := q) (o := o) (r := r)
    (opTag := opTag) (a := a) (ℓ := ℓ) hfront
  dsimp only at hloop
  rw [← hocc_a1] at hloop
  unfold scanClusterProg
  simp only [pure_bind]
  refine (hocc.call_eq (c₂ := 1 + 3 * ℓ) subset_rfl
    (hoccQ.call_eq (c₂ := 3 * ℓ) subset_rfl ?_)).mono (by omega) fun _ _ => id
  exact hloop.call_eq (c₂ := 0) subset_rfl
    (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl⟩)

private abbrev copySlotProg (d : ClusterInput) (src dst next : ℕ) : Memory.Prog ℕ := do
  let runBit ← readRunStartProg (d, src)
  let remVal ← readRemProg (d, src)
  let _ ← writeRunStartProg (d, (dst, runBit))
  let _ ← writeRemProg (d, (dst, remVal))
  pure next

private theorem framedTriple_copySlot_mk {srcIdx dstIdx next : ℕ} {s : Memory.State}
    (hws : WriteWidthSafe W (mkClusterInput base w w₀ n k q r opTag))
    (hwf : Memory.WellFormed W s) (hfront : base + space w w₀ n k ≤ s.frontier) :
    let d := mkClusterInput base w w₀ n k q r opTag
    let st := extractFilterState base w w₀ n k s.mem
    let src := probeSlot (quotBits w₀ n) o srcIdx
    let dst := probeSlot (quotBits w₀ n) o dstIdx
    Memory.FramedTriple W s (copySlotProg d (o.val + srcIdx) (o.val + dstIdx) next) 6
      (slotRegion base w w₀ n k) fun res t =>
        res = next ∧ t.frontier = s.frontier ∧ Memory.WellFormed W t ∧
        extractFilterState base w w₀ n k t.mem =
          (st.setRunStart dst (st.isRunStart src)).setRem dst (st.remAt src) := by
  intro d st src dst
  have hr1 := framedTriple_readRunStart_mk (W := W) (q := q) (r := r) (opTag := opTag)
    (idx := o.val + srcIdx) hfront
  have hr2 := framedTriple_readRem_mk (W := W) (q := q) (r := r) (opTag := opTag)
    (idx := o.val + srcIdx) hfront
  rw [maskedSlot_probeSlot o srcIdx] at hr1 hr2
  have hw1 := framedTriple_writeRunStart_mk (W := W) (idx := o.val + dstIdx)
    (bval := st.isRunStart src) hws hwf hfront
  rw [maskedSlot_probeSlot o dstIdx] at hw1
  unfold copySlotProg
  refine hr1.call_eq (c₂ := 5) (Set.empty_subset _)
    (hr2.call_eq (c₂ := 4) (Set.empty_subset _)
      (hw1.call (c₂ := 2) subset_rfl fun _ t₁ ⟨hfr₁, hwf₁, hext₁⟩ _ => ?_))
  have hw2 := framedTriple_writeRem_mk (W := W) (idx := o.val + dstIdx)
    (r' := st.remAt src) hws hwf₁ (hfr₁.symm ▸ hfront)
  rw [maskedSlot_probeSlot o dstIdx] at hw2
  exact hw2.call (c₂ := 0) subset_rfl fun _ t₂ ⟨hfr₂, hwf₂, hext₂⟩ _ =>
    Memory.FramedTriple.pure (c := 0) ⟨rfl, hfr₂.trans hfr₁, hwf₂, by rw [hext₂, hext₁]⟩

private theorem framedTriple_shiftRight_mk {s_idx ℓ : ℕ} {s : Memory.State}
    (hs_le : s_idx ≤ ℓ) (hws : WriteWidthSafe W (mkClusterInput base w w₀ n k q r opTag))
    (hwf : Memory.WellFormed W s) (hfront : base + space w w₀ n k ≤ s.frontier) :
    let d := mkClusterInput base w w₀ n k q r opTag
    Memory.FramedTriple W s (shiftRightProg ((d, o.val), (ℓ, ℓ - s_idx)))
      (6 * (ℓ - s_idx)) (slotRegion base w w₀ n k) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed W t ∧
        extractFilterState base w w₀ n k t.mem =
          shiftRight (extractFilterState base w w₀ n k s.mem) o s_idx (ℓ - s_idx) := by
  intro d
  let st₀ := extractFilterState base w w₀ n k s.mem
  let rem := ℓ - s_idx
  refine (Memory.FramedTriple.iterate
    (body := shiftRightStep) (safe := fun _ _ _ => True)
    (d := (d, o.val)) (n := rem) (a₀ := ℓ) (c := 6) (S := slotRegion base w w₀ n k)
    (fun j pos t => pos = s_idx + (rem - j) ∧ t.frontier = s.frontier ∧ Memory.WellFormed W t ∧
      shiftRight (extractFilterState base w w₀ n k t.mem) o s_idx (rem - j) =
        shiftRight st₀ o s_idx rem)
    ⟨by omega, rfl, hwf, rfl⟩
    (fun j hj pos t ⟨hpos, hfr, hwf_t, hsh⟩ _ => ⟨trivial, by
      subst pos
      let m := rem - (j + 1)
      have hm_eq : rem - j = m + 1 := by omega
      have hprog : shiftRightStep ((d, o.val), s_idx + (rem - j)) =
          copySlotProg d (o.val + (s_idx + m)) (o.val + (s_idx + m + 1)) (s_idx + m) := by
        simp only [shiftRightStep, copySlotProg, pure_bind, hm_eq]
        rw [show s_idx + (m + 1) - 1 = s_idx + m by omega,
          show s_idx + (m + 1) = s_idx + m + 1 by omega]
      rw [hprog]
      exact (framedTriple_copySlot_mk (o := o) hws hwf_t (hfr.symm ▸ hfront)).mono le_rfl
        fun _ t' ⟨hres, hfr', hwf', hext'⟩ =>
          ⟨hres, hfr'.trans hfr, hwf', by
            rw [← hsh, hm_eq, shiftRight]; dsimp only; rw [hext']⟩⟩)
    fun _ t ⟨_, hfr, hwf_t, hsh⟩ _ =>
      ⟨hfr, hwf_t, by simpa only [Nat.sub_self, shiftRight] using hsh⟩).2

private theorem framedTriple_insertAfterScan_mk {a ℓ : ℕ} {s : Memory.State}
    (hq : probeSlot (quotBits w₀ n) o a = q)
    (hws : WriteWidthSafe W (mkClusterInput base w w₀ n k q r opTag))
    (hwf : Memory.WellFormed W s) (hfront : base + space w w₀ n k ≤ s.frontier) :
    let d := mkClusterInput base w w₀ n k q r opTag
    let st := extractFilterState base w w₀ n k s.mem
    let s₀ := calcRunStart st o a ℓ
    let s_idx := calcTargetSlot st o a ℓ r
    Memory.FramedTriple W s
      (insertAfterScanProg ((d, o.val), (((st.isOcc q).toNat, ℓ), (s₀, s_idx))))
      (6 * ℓ + 10) (slotRegion base w w₀ n k) fun res t =>
        res = 0 ∧ t.frontier = s.frontier ∧
        extractFilterState base w w₀ n k t.mem = insertCluster st o a ℓ r := by
  intro d st s₀ s_idx
  have hs_le : s_idx ≤ ℓ := (List.length_filter_le _ _).trans (by simp)
  have h1 : Memory.FramedTriple W s
      (insertClearOldProg ((d, o.val), ((st.isOcc q).toNat, (s₀, s_idx)))) 2
      (slotRegion base w w₀ n k) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed W t ∧
        extractFilterState base w w₀ n k t.mem =
          if st.isOcc q && decide (s_idx = s₀) then
            st.setRunStart (probeSlot (quotBits w₀ n) o s₀) false else st := by
    simp only [insertClearOldProg, pure_bind]
    cases st.isOcc q <;> by_cases hs : s_idx = s₀
    · simp only [Bool.toNat_false, Bool.false_and]; exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl⟩
    · simp only [Bool.toNat_false, Bool.false_and]; exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl⟩
    · simp only [Bool.toNat_true, ↓reduceIte, hs, Bool.true_and, decide_true]
      have hw := framedTriple_writeRunStart_mk (W := W) (idx := o.val + s₀) (bval := false)
        hws hwf hfront
      rwa [maskedSlot_probeSlot o s₀] at hw
    · simp only [Bool.toNat_true, ↓reduceIte, hs, Bool.true_and, decide_false, Bool.false_eq_true]
      exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl⟩
  unfold insertAfterScanProg; simp only [pure_bind]
  refine (h1.call (c₂ := 6 * (ℓ - s_idx) + 8) subset_rfl fun _ t₁ ⟨hfr₁, hwf₁, hext₁⟩ _ => ?_).mono
    (by have := Nat.mul_le_mul_left 6 (Nat.sub_le ℓ s_idx); omega) fun _ _ => id
  refine (framedTriple_shiftRight_mk (o := o) hs_le hws hwf₁ (hfr₁.symm ▸ hfront)).call (c₂ := 8)
    subset_rfl fun _ t₂ ⟨hfr₂, hwf₂, hext₂⟩ _ => ?_
  unfold insertWriteNewProg; simp only [pure_bind]
  have hisStart : (if s_idx = s₀ then 1 else 0) = (decide (s_idx = s₀)).toNat := by
    by_cases h : s_idx = s₀ <;> simp [h]
  rw [hisStart, show d.qVal = q.val from rfl, show d.rVal = r.val from rfl]
  have hw1 := framedTriple_writeRunStart_mk (W := W) (idx := o.val + s_idx)
    (bval := decide (s_idx = s₀)) hws hwf₂ ((hfr₂.trans hfr₁).symm ▸ hfront)
  rw [maskedSlot_probeSlot o s_idx] at hw1
  refine hw1.call (c₂ := 6) subset_rfl fun _ t₃ ⟨hfr₃, hwf₃, hext₃⟩ _ => ?_
  have hw2 := framedTriple_writeRem_mk (W := W) (idx := o.val + s_idx) (r' := r)
    hws hwf₃ (((hfr₃.trans hfr₂).trans hfr₁).symm ▸ hfront)
  rw [maskedSlot_probeSlot o s_idx] at hw2
  refine hw2.call (c₂ := 4) subset_rfl fun _ t₄ ⟨hfr₄, hwf₄, hext₄⟩ _ => ?_
  have hw3 := framedTriple_writeOcc_mk (W := W) (idx := q.val) (bval := true)
    hws hwf₄ ((((hfr₄.trans hfr₃).trans hfr₂).trans hfr₁).symm ▸ hfront)
  rw [maskedSlot_fin q] at hw3
  refine hw3.call (c₂ := 2) subset_rfl fun _ t₅ ⟨hfr₅, hwf₅, hext₅⟩ _ => ?_
  have hw4 := framedTriple_writeFull_mk (W := W) (idx := o.val + ℓ) (bval := true)
    hws hwf₅ (((((hfr₅.trans hfr₄).trans hfr₃).trans hfr₂).trans hfr₁).symm ▸ hfront)
  rw [maskedSlot_probeSlot o ℓ] at hw4
  exact hw4.call (c₂ := 0) subset_rfl fun _ t₆ ⟨hfr₆, _, hext₆⟩ _ =>
    Memory.FramedTriple.pure (c := 0)
      ⟨rfl, ((((hfr₆.trans hfr₅).trans hfr₄).trans hfr₃).trans hfr₂).trans hfr₁, by
        rw [hext₆, hext₅, hext₄, hext₃, hext₂, hext₁]
        dsimp only [insertCluster, s₀, s_idx]; rw [hq]⟩

private theorem framedTriple_shiftLeft_mk {s_idx rem : ℕ} {s : Memory.State}
    (hws : WriteWidthSafe W (mkClusterInput base w w₀ n k q r opTag))
    (hwf : Memory.WellFormed W s) (hfront : base + space w w₀ n k ≤ s.frontier) :
    let d := mkClusterInput base w w₀ n k q r opTag
    Memory.FramedTriple W s (shiftLeftProg ((d, o.val), (s_idx, rem)))
      (6 * rem) (slotRegion base w w₀ n k) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed W t ∧
        extractFilterState base w w₀ n k t.mem =
          shiftLeft (extractFilterState base w w₀ n k s.mem) o s_idx rem := by
  intro d
  let st₀ := extractFilterState base w w₀ n k s.mem
  refine (Memory.FramedTriple.iterate
    (body := shiftLeftStep) (safe := fun _ _ _ => True)
    (d := (d, o.val)) (n := rem) (a₀ := s_idx) (c := 6) (S := slotRegion base w w₀ n k)
    (fun j pos t => pos = s_idx + j ∧ t.frontier = s.frontier ∧ Memory.WellFormed W t ∧
      shiftLeft (extractFilterState base w w₀ n k t.mem) o (s_idx + j) (rem - j) =
        shiftLeft st₀ o s_idx rem)
    ⟨(Nat.add_zero _).symm, rfl, hwf, rfl⟩
    (fun j hj pos t ⟨hpos, hfr, hwf_t, hsh⟩ _ => ⟨trivial, by
      subst pos
      have hm_eq : rem - j = (rem - (j + 1)) + 1 := by omega
      exact (framedTriple_copySlot_mk (o := o) (srcIdx := s_idx + j + 1)
        (dstIdx := s_idx + j) (next := s_idx + j + 1) hws hwf_t (hfr.symm ▸ hfront)).mono le_rfl
        fun _ t' ⟨hres, hfr', hwf', hext'⟩ =>
          ⟨hres.trans (Nat.add_assoc _ _ _), hfr'.trans hfr, hwf', by
            rw [← hsh, hm_eq, shiftLeft]; dsimp only; rw [hext', Nat.add_assoc]⟩⟩)
    fun _ t ⟨_, hfr, hwf_t, hsh⟩ _ =>
      ⟨hfr, hwf_t, by simpa only [Nat.sub_self, shiftLeft] using hsh⟩).2

private theorem framedTriple_deleteAfterScan_mk {a ℓ : ℕ} {s : Memory.State}
    (hq : probeSlot (quotBits w₀ n) o a = q)
    (hws : WriteWidthSafe W (mkClusterInput base w w₀ n k q r opTag))
    (hwf : Memory.WellFormed W s) (hfront : base + space w w₀ n k ≤ s.frontier) :
    let d := mkClusterInput base w w₀ n k q r opTag
    let st := extractFilterState base w w₀ n k s.mem
    let s₀ := calcRunStart st o a ℓ
    let s_idx := calcTargetSlot st o a ℓ r
    let e := calcDeleteStop st o a ℓ
    Memory.FramedTriple W s (deleteAfterScanProg ((d, o.val), ((s₀, s_idx), e)))
      (6 * e + 9) (slotRegion base w w₀ n k) fun res t =>
        res = 0 ∧ t.frontier = s.frontier ∧
        (s_idx < e → extractFilterState base w w₀ n k t.mem = deleteCluster st o a ℓ r) := by
  dsimp only
  let d := mkClusterInput base w w₀ n k q r opTag
  let st := extractFilterState base w w₀ n k s.mem
  let s₀ := calcRunStart st o a ℓ
  let s_idx := calcTargetSlot st o a ℓ r
  let e := calcDeleteStop st o a ℓ
  unfold deleteAfterScanProg
  dsimp only
  by_cases hlt : s_idx < e
  · rw [ite_eq_left hlt]
    simp only [pure_bind]
    let hasMore := decide (s₀ + 1 < e) && !st.isRunStart (probeSlot (quotBits w₀ n) o (s₀ + 1))
    have h0 : Memory.FramedTriple W s (deleteHasMoreProg ((d, o.val), (s₀, e))) 1 ∅ fun res t =>
        res = hasMore.toNat ∧ t = s := by
      unfold deleteHasMoreProg
      dsimp only
      by_cases h1 : s₀ + 1 < e
      · rw [ite_eq_left h1]
        have hrd := framedTriple_readRunStart_mk (W := W) (q := q) (r := r) (opTag := opTag)
          (idx := o.val + (s₀ + 1)) hfront
        rw [maskedSlot_probeSlot o (s₀ + 1)] at hrd
        refine hrd.call_eq (c₂ := 0) subset_rfl ?_
        change Memory.FramedTriple W s
          (if (st.isRunStart (probeSlot (quotBits w₀ n) o (s₀ + 1))).toNat = 0 then pure 1
            else pure 0) 0 ∅ fun res t =>
            res = (decide (s₀ + 1 < e) &&
              !st.isRunStart (probeSlot (quotBits w₀ n) o (s₀ + 1))).toNat ∧ t = s
        cases st.isRunStart (probeSlot (quotBits w₀ n) o (s₀ + 1)) <;>
          exact Memory.FramedTriple.pure (c := 0) ⟨by simp [h1], rfl⟩
      · rw [ite_eq_right h1]
        exact Memory.FramedTriple.pure (c := 1) ⟨by simp [hasMore, h1], rfl⟩
    have hmul : 1 + (6 * (e - 1 - s_idx) + 8) ≤ 6 * e + 9 := by
      rw [Nat.add_left_comm]
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_left 6 ((Nat.sub_le _ _).trans (Nat.sub_le _ _))) 9
    refine (?_ : Memory.FramedTriple W s _ (1 + (6 * (e - 1 - s_idx) + 8))
      (slotRegion base w w₀ n k) _).mono hmul fun _ _ => id
    refine h0.call_eq (c₂ := 6 * (e - 1 - s_idx) + 8) (Set.empty_subset _) ?_
    refine (framedTriple_shiftLeft_mk (W := W) (o := o) (s_idx := s_idx)
      (rem := e - 1 - s_idx) hws hwf hfront).call (c₂ := 8) subset_rfl ?_
    rintro _ t₁ ⟨hfr₁, hwf₁, hext₁⟩ _
    have h2 : Memory.FramedTriple W t₁
        (deleteUpdateRunProg ((d, o.val), (hasMore.toNat, (s₀, s_idx)))) 2
        (slotRegion base w w₀ n k) fun _ t₂ =>
          t₂.frontier = t₁.frontier ∧ Memory.WellFormed W t₂ ∧
          extractFilterState base w w₀ n k t₂.mem =
            if !hasMore then (extractFilterState base w w₀ n k t₁.mem).setOcc q false
            else if s_idx = s₀ then
              (extractFilterState base w w₀ n k t₁.mem).setRunStart
                (probeSlot (quotBits w₀ n) o s₀) true
            else extractFilterState base w w₀ n k t₁.mem := by
      simp only [deleteUpdateRunProg, pure_bind]
      rcases Bool.dichotomy hasMore with hmore | hmore <;> rw [hmore]
      · simp only [Bool.toNat_false, ↓reduceIte, Bool.not_false]
        have hw := framedTriple_writeOcc_mk (W := W) (idx := q.val) (bval := false)
          hws hwf₁ (hfr₁.symm ▸ hfront)
        rwa [maskedSlot_fin q] at hw
      · simp only [Bool.toNat_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right Nat.one_ne_zero]
        by_cases hs : s_idx = s₀
        · rw [ite_eq_left hs, ite_eq_left hs]
          have hw := framedTriple_writeRunStart_mk (W := W) (idx := o.val + s₀) (bval := true)
            hws hwf₁ (hfr₁.symm ▸ hfront)
          rwa [maskedSlot_probeSlot o s₀] at hw
        · rw [ite_eq_right hs, ite_eq_right hs]
          exact Memory.FramedTriple.pure (c := 2) ⟨rfl, hwf₁, rfl⟩
    refine h2.call (c₂ := 6) subset_rfl ?_
    rintro _ t₂ ⟨hfr₂, hwf₂, hext₂⟩ _
    unfold deleteClearEndProg
    simp only [pure_bind, bind_assoc]
    have hw1 := framedTriple_writeFull_mk (W := W) (idx := o.val + (e - 1)) (bval := false)
      hws hwf₂ ((hfr₂.trans hfr₁).symm ▸ hfront)
    rw [maskedSlot_probeSlot o (e - 1)] at hw1
    refine hw1.call (c₂ := 4) subset_rfl ?_
    rintro _ t₃ ⟨hfr₃, hwf₃, hext₃⟩ _
    have hw2 := framedTriple_writeRunStart_mk (W := W) (idx := o.val + (e - 1)) (bval := false)
      hws hwf₃ (((hfr₃.trans hfr₂).trans hfr₁).symm ▸ hfront)
    rw [maskedSlot_probeSlot o (e - 1)] at hw2
    refine hw2.call (c₂ := 2) subset_rfl ?_
    rintro _ t₄ ⟨hfr₄, hwf₄, hext₄⟩ _
    have hw3 := framedTriple_writeRem_mk (W := W) (idx := o.val + (e - 1))
      (r' := ⟨0, Nat.two_pow_pos _⟩) hws hwf₄
      ((((hfr₄.trans hfr₃).trans hfr₂).trans hfr₁).symm ▸ hfront)
    rw [maskedSlot_probeSlot o (e - 1)] at hw3
    refine hw3.call (c₂ := 0) subset_rfl ?_
    rintro _ t₅ ⟨hfr₅, _, hext₅⟩ _
    exact Memory.FramedTriple.pure (c := 0)
      ⟨rfl, (((hfr₅.trans hfr₄).trans hfr₃).trans hfr₂).trans hfr₁, fun _ => by
        rw [hext₅, hext₄, hext₃, hext₂, hext₁]
        change _ = deleteCluster st o a ℓ r
        unfold deleteCluster
        dsimp only
        rw [hq]⟩
  · rw [ite_eq_right hlt]
    exact Memory.FramedTriple.pure (c := 6 * e + 9) ⟨rfl, rfl, fun h => (hlt h).elim⟩

private theorem calcDeleteStop_le {b f : ℕ} (st : FilterState b f) (o : Fin (2 ^ b)) (a ℓ : ℕ) :
    calcDeleteStop st o a ℓ ≤ ℓ := by
  dsimp only [calcDeleteStop, calcDeleteStopPrefix]
  cases h : List.filter
      (fun k => decide (a < k ∧ occBefore st o k < runsBefore st o (k + 1))) (List.range ℓ) with
  | nil => exact le_rfl
  | cons x _ =>
    have hx : x ∈ List.filter
        (fun k => decide (a < k ∧ occBefore st o k < runsBefore st o (k + 1)))
        (List.range ℓ) := by rw [h]; exact List.mem_cons_self
    exact (List.mem_range.mp (List.mem_of_mem_filter hx)).le

private theorem framedTriple_clusterOp_at {a ℓ : ℕ} {s : Memory.State}
    (hext : (Memory.spec 0).clientResult s
      (findClusterProg (mkClusterInput base w w₀ n k q r opTag)) = (o.val, (a, ℓ)))
    (ha_le : a ≤ ℓ) (hq : probeSlot (quotBits w₀ n) o a = q)
    (hws : WriteWidthSafe W (mkClusterInput base w w₀ n k q r opTag))
    (hwf : Memory.WellFormed W s) (hfront : base + space w w₀ n k ≤ s.frontier) :
    let d := mkClusterInput base w w₀ n k q r opTag
    let st := extractFilterState base w w₀ n k s.mem
    Memory.FramedTriple W s (clusterOpProg d) (11 * ℓ + 13) (slotRegion base w w₀ n k)
      fun res s' =>
        s'.frontier = s.frontier ∧
        (opTag = 0 → res = 0 ∧
          extractFilterState base w w₀ n k s'.mem = insertCluster st o a ℓ r) ∧
        (opTag = 1 → calcTargetSlot st o a ℓ r < calcDeleteStop st o a ℓ → res = 0 ∧
          extractFilterState base w w₀ n k s'.mem = deleteCluster st o a ℓ r) ∧
        (opTag ≠ 0 → opTag ≠ 1 →
          res = (st.isOcc q).toNat * (queryAnyPrefix st o a ℓ r).toNat ∧ s' = s) := by
  intro d st
  have hfc : Memory.FramedTriple W s (findClusterProg d) (ℓ + 2) ∅
      fun res t => res = (o.val, (a, ℓ)) ∧ t = s := by
    have h0 := framedTriple_findCluster_mk (W := W) (q := q) (r := r) (opTag := opTag) hfront
    dsimp only at h0
    rw [hext] at h0
    exact h0
  have hsc := framedTriple_scanCluster_mk (W := W) (q := q) (o := o) (r := r)
    (opTag := opTag) (a := a) (ℓ := ℓ) ha_le hq hfront
  unfold clusterOpProg
  refine (hfc.call_eq (c₂ := 4 * ℓ + 1 + (6 * ℓ + 10)) (Set.empty_subset _)
    (hsc.call_eq (c₂ := 6 * ℓ + 10) (Set.empty_subset _) ?_)).mono
      (by omega) fun _ _ => id
  unfold clusterDispatchProg
  dsimp only
  rw [show d.opTag = opTag from rfl]
  by_cases h0 : opTag = 0
  · rw [ite_eq_left h0]
    exact (framedTriple_insertAfterScan_mk (o := o) hq hws hwf hfront).mono le_rfl
      fun _ _ ⟨hr, hfr, he⟩ =>
        ⟨hfr, fun _ => ⟨hr, he⟩, fun h1 _ => (by omega : False).elim, fun hn0 _ => (hn0 h0).elim⟩
  · rw [ite_eq_right h0]
    by_cases h1 : opTag = 1
    · rw [ite_eq_left h1]
      have hdel_le := calcDeleteStop_le (extractFilterState base w w₀ n k s.mem) o a ℓ
      exact (framedTriple_deleteAfterScan_mk (o := o) hq hws hwf hfront).mono
        (by omega) fun _ _ ⟨hr, hfr, he⟩ =>
          ⟨hfr, fun h0' => (h0 h0').elim, fun _ hlt => ⟨hr, he hlt⟩, fun _ hn1 => (hn1 h1).elim⟩
    · rw [ite_eq_right h1]
      exact Memory.FramedTriple.pure
        ⟨rfl, fun h0' => (h0 h0').elim, fun h1' _ => (h1 h1').elim, fun _ _ => ⟨rfl, rfl⟩⟩

end FramedSpecs

/-! ### 8.3 Public admissibility, cost, and `FilterInv` refinement endpoints -/

/-- Memory admissibility (`ValidHistory`) of `clusterOpProg` on `mkClusterInput`. -/
theorem validHistory_clusterOp_mk {base w w₀ n k : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfront : base + space w w₀ n k ≤ s.frontier)
    (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k)) {opTag : ℕ}
    (hcs : ClusterSafe w (mkClusterInput base w w₀ n k q r opTag)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (clusterOpProg (mkClusterInput base w w₀ n k q r opTag))) := by
  obtain ⟨o, hext, ha_le, hq⟩ :=
    clientResult_findCluster_probe_mk (base := base) (w := w) (w₀ := w₀) (n := n) (k := k)
      (q := q) (r := r) (opTag := opTag) s
  exact (framedTriple_clusterOp_at hext ha_le hq hcs.writeWidthSafe hwf hfront).validHistory

private theorem filterInv_cluster_congr {U b f n : ℕ} {S : Finset (Fin U)}
    {quot : Fin U → Fin (2 ^ b)} {rem : Fin U → Fin (2 ^ f)}
    {st₁ st₂ : FilterState b f} (h : st₁ = st₂)
    (h₁ : FilterInv n S quot rem st₁) (h₂ : FilterInv n S quot rem st₂)
    (hS_lt : #S < 2 ^ b) (q : Fin (2 ^ b)) :
    (h₁.clusterStart hS_lt q).val = (h₂.clusterStart hS_lt q).val ∧
    h₁.backLen hS_lt q = h₂.backLen hS_lt q ∧
    h₁.clusterLen hS_lt q = h₂.clusterLen hS_lt q := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

private theorem clusterOp_filterInv_spec {U : ℕ} {S : Finset (Fin U)} (base w w₀ n k : ℕ)
    {quot : Fin U → Fin (2 ^ quotBits w₀ n)} {rem : Fin U → Fin (2 ^ remBits w₀ k)}
    (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k)) (opTag : ℕ) (s : Memory.State)
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) {d : ClusterInput}
    (hd : d = mkClusterInput base w w₀ n k q r opTag) :
    memoryCost (clusterOpProg d) s ≤ 11 * hinv.clusterLen hS_lt q + 13 ∧
    SlotFrame base w w₀ n k s ((Memory.spec 0).clientState s (clusterOpProg d)) ∧
    (opTag = 0 →
      (Memory.spec 0).clientResult s (clusterOpProg d) = 0 ∧
      extractFilterState base w w₀ n k ((Memory.spec 0).clientState s (clusterOpProg d)).mem =
        insertCluster (extractFilterState base w w₀ n k s.mem)
          (hinv.clusterStart hS_lt q) (hinv.backLen hS_lt q) (hinv.clusterLen hS_lt q) r) ∧
    (opTag = 1 →
      calcTargetSlot (extractFilterState base w w₀ n k s.mem)
        (hinv.clusterStart hS_lt q) (hinv.backLen hS_lt q) (hinv.clusterLen hS_lt q) r <
      calcDeleteStop (extractFilterState base w w₀ n k s.mem)
        (hinv.clusterStart hS_lt q) (hinv.backLen hS_lt q) (hinv.clusterLen hS_lt q) →
      (Memory.spec 0).clientResult s (clusterOpProg d) = 0 ∧
      extractFilterState base w w₀ n k ((Memory.spec 0).clientState s (clusterOpProg d)).mem =
        deleteCluster (extractFilterState base w w₀ n k s.mem)
          (hinv.clusterStart hS_lt q) (hinv.backLen hS_lt q) (hinv.clusterLen hS_lt q) r) ∧
    (opTag ≠ 0 → opTag ≠ 1 →
      (Memory.spec 0).clientResult s (clusterOpProg d) =
        ((extractFilterState base w w₀ n k s.mem).isOcc q).toNat *
          (queryAnyPrefix (extractFilterState base w w₀ n k s.mem)
            (hinv.clusterStart hS_lt q) (hinv.backLen hS_lt q) (hinv.clusterLen hS_lt q) r).toNat ∧
      (Memory.spec 0).clientState s (clusterOpProg d) = s) := by
  let F := base + space w w₀ n k
  let sp := padState F s
  let d₀ := mkClusterInput base w w₀ n k q r opTag
  have hst_pad : extractFilterState base w w₀ n k sp.mem =
      extractFilterState base w w₀ n k s.mem :=
    extractFilterState_padState base w w₀ n k s
  have hinv_sp : FilterInv n S quot rem (extractFilterState base w w₀ n k sp.mem) :=
    hst_pad.symm ▸ hinv
  have hext_sp := clientResult_findCluster_mk (opTag := opTag) (q := q) (r := r) sp hinv_sp hS_lt
  obtain ⟨hcl₁, hcl₂, hcl₃⟩ := filterInv_cluster_congr hst_pad hinv_sp hinv hS_lt q
  rw [hcl₁, hcl₂, hcl₃] at hext_sp
  have hq : probeSlot (quotBits w₀ n) (hinv.clusterStart hS_lt q) (hinv.backLen hS_lt q) = q := by
    simpa [FilterInv.clusterStart] using probeSlot_backSlot_add q (hinv.backLen hS_lt q) 0
  have hraw := framedTriple_clusterOp_at (W := padWidth F d₀ s)
    (o := hinv.clusterStart hS_lt q) (a := hinv.backLen hS_lt q) (ℓ := hinv.clusterLen hS_lt q)
    hext_sp (Nat.le_add_right _ _) hq
    (writeWidthSafe_padWidth F base w w₀ n k q r opTag s) (wellFormed_padState F d₀ s) le_rfl
  dsimp only at hraw
  rw [← hd] at hraw
  obtain ⟨hmc, hframe, t', ⟨_, h0_p, h1_p, hq_p⟩, hext_t', hst_eq⟩ :=
    framedTriple_transfer_noAlloc (noAlloc_clusterOpProg d) hraw
  rw [hst_pad] at h0_p h1_p hq_p
  exact ⟨hmc, hframe,
    fun h0 => ⟨(h0_p h0).1, hext_t'.trans (h0_p h0).2⟩,
    fun h1 hlt => ⟨(h1_p h1 hlt).1, hext_t'.trans (h1_p h1 hlt).2⟩,
    fun hn0 hn1 => ⟨(hq_p hn0 hn1).1, hst_eq (hq_p hn0 hn1).2⟩⟩

/-- On any `FilterInv`-valid state, `clusterOpProg` performs at most `11 * ℓ + 13` memory
operations on a cluster of length `ℓ = hinv.clusterLen hS_lt q`. -/
theorem memoryCost_clusterOp_mk_le {U : ℕ} {S : Finset (Fin U)} (base w w₀ n k : ℕ)
    {quot : Fin U → Fin (2 ^ quotBits w₀ n)} {rem : Fin U → Fin (2 ^ remBits w₀ k)}
    (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k))
    (opTag : ℕ) (s : Memory.State)
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    memoryCost (clusterOpProg (mkClusterInput base w w₀ n k q r opTag)) s ≤
      11 * hinv.clusterLen hS_lt q + 13 :=
  (clusterOp_filterInv_spec base w w₀ n k q r opTag s hinv hS_lt rfl).1

private theorem FilterInv.calcTargetSlot_lt_calcDeleteStop_of_mem {U b f n : ℕ}
    {S : Finset (Fin U)} {quot : Fin U → Fin (2 ^ b)} {rem : Fin U → Fin (2 ^ f)}
    {st : FilterState b f} (hinv : FilterInv n S quot rem st)
    (hS_lt : #S < 2 ^ b) {u : Fin U} (hu : u ∈ S) :
    let q := quot u
    let o := hinv.clusterStart hS_lt q
    let a := hinv.backLen hS_lt q
    let ℓ := hinv.clusterLen hS_lt q
    calcTargetSlot st o a ℓ (rem u) < calcDeleteStop st o a ℓ := by
  intro q o a ℓ
  have hq_probe : q = probeSlot b o a := by
    simpa [o, FilterInv.clusterStart] using (probeSlot_backSlot_add q a 0).symm
  have ha_lt : a < ℓ := Nat.lt_add_of_pos_right (hinv.fwdLen_pos_of_mem hS_lt hu)
  have hvalid₀ := hinv.intervalValid_cluster hS_lt q
  obtain ⟨ha_lt_e, _, he_run, _⟩ := hvalid₀.calcDeleteStop_spec hinv.isOcc_eq ha_lt
  have hs_eq := hvalid₀.calcTargetSlot_eq hinv.isOcc_eq ha_lt (rem u)
  have hr_mem : rem u ∈ bucketRun S quot rem (probeSlot b o a) :=
    (mem_bucketRun_iff S quot rem _ (rem u)).mpr ⟨u, hu, hq_probe, rfl⟩
  have hcnt_lt : (bucketRun S quot rem (probeSlot b o a)).countP (· < rem u) <
      (bucketRun S quot rem (probeSlot b o a)).length :=
    Nat.lt_of_le_of_ne List.countP_le_length fun h =>
      lt_irrefl (rem u) (by simpa using List.countP_eq_length.mp h (rem u) hr_mem)
  rw [hs_eq]
  exact (Nat.add_lt_add_left hcnt_lt _).trans_le
    (by rw [← runOffset_succ, ← he_run]; exact runOffset_mono S quot rem o ha_lt_e)

theorem clusterOpProg_mk_insert {U : ℕ} {S : Finset (Fin U)} (base w w₀ n k : ℕ)
    {quot : Fin U → Fin (2 ^ quotBits w₀ n)} {rem : Fin U → Fin (2 ^ remBits w₀ k)}
    (u : Fin U) (s : Memory.State)
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    let d := mkClusterInput base w w₀ n k (quot u) (rem u) 0
    (Memory.spec 0).clientResult s (clusterOpProg d) = 0 ∧
    extractFilterState base w w₀ n k ((Memory.spec 0).clientState s (clusterOpProg d)).mem =
      hinv.insertState hS_lt u ∧
    SlotFrame base w w₀ n k s ((Memory.spec 0).clientState s (clusterOpProg d)) := by
  intro d
  obtain ⟨_, hframe, hins, _, _⟩ :=
    clusterOp_filterInv_spec base w w₀ n k (quot u) (rem u) 0 s hinv hS_lt (d := d) rfl
  dsimp only [FilterInv.insertState]
  exact ⟨(hins rfl).1, (hins rfl).2, hframe⟩

theorem clusterOpProg_mk_delete {U : ℕ} {S : Finset (Fin U)} (base w w₀ n k : ℕ)
    {quot : Fin U → Fin (2 ^ quotBits w₀ n)} {rem : Fin U → Fin (2 ^ remBits w₀ k)}
    {u : Fin U} (hu : u ∈ S) (s : Memory.State)
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    let d := mkClusterInput base w w₀ n k (quot u) (rem u) 1
    (Memory.spec 0).clientResult s (clusterOpProg d) = 0 ∧
    extractFilterState base w w₀ n k ((Memory.spec 0).clientState s (clusterOpProg d)).mem =
      hinv.deleteState hS_lt u ∧
    SlotFrame base w w₀ n k s ((Memory.spec 0).clientState s (clusterOpProg d)) := by
  intro d
  obtain ⟨_, hframe, _, hdel, _⟩ :=
    clusterOp_filterInv_spec base w w₀ n k (quot u) (rem u) 1 s hinv hS_lt (d := d) rfl
  have hd := hdel rfl (hinv.calcTargetSlot_lt_calcDeleteStop_of_mem hS_lt hu)
  dsimp only [FilterInv.deleteState]
  exact ⟨hd.1, hd.2, hframe⟩

theorem clusterOpProg_mk_query {U : ℕ} {S : Finset (Fin U)} (base w w₀ n k : ℕ)
    {quot : Fin U → Fin (2 ^ quotBits w₀ n)} {rem : Fin U → Fin (2 ^ remBits w₀ k)}
    (u : Fin U) (s : Memory.State)
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    let d := mkClusterInput base w w₀ n k (quot u) (rem u) 2
    (Memory.spec 0).clientResult s (clusterOpProg d) =
      (decide (rem u ∈ bucketRun S quot rem (quot u))).toNat ∧
    (Memory.spec 0).clientState s (clusterOpProg d) = s := by
  intro d
  obtain ⟨_, _, _, _, hqry⟩ :=
    clusterOp_filterInv_spec base w w₀ n k (quot u) (rem u) 2 s hinv hS_lt (d := d) rfl
  obtain ⟨hres, hst⟩ := hqry (by decide) (by decide)
  refine ⟨hres.trans ?_, hst⟩
  have hq : probeSlot (quotBits w₀ n) (hinv.clusterStart hS_lt (quot u))
      (hinv.backLen hS_lt (quot u)) = quot u := by
    simpa [FilterInv.clusterStart] using
      probeSlot_backSlot_add (quot u) (hinv.backLen hS_lt (quot u)) 0
  have hq_eq : queryCluster (extractFilterState base w w₀ n k s.mem)
      (hinv.clusterStart hS_lt (quot u)) (hinv.backLen hS_lt (quot u))
      (hinv.clusterLen hS_lt (quot u)) (rem u) =
      decide (rem u ∈ bucketRun S quot rem (quot u)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (hinv.querySlot_eq_true_iff hS_lt u).trans (mem_bucketRun_iff S quot rem ..).symm
  rw [← hq_eq]; dsimp only [queryCluster]; rw [hq]
  cases (extractFilterState base w w₀ n k s.mem).isOcc (quot u) <;>
    cases queryAnyPrefix (extractFilterState base w w₀ n k s.mem)
      (hinv.clusterStart hS_lt (quot u)) (hinv.backLen hS_lt (quot u))
      (hinv.clusterLen hS_lt (quot u)) (rem u) <;> rfl

end Cslib.DataStructure.ApproximateMembership.QuotientFilter
