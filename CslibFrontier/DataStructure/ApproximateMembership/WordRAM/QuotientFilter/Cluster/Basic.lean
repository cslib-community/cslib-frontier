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
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# Cluster Input Records, Safety Invariants, and Bit-Packed Slot Accessors

This module defines the runtime input record (`ClusterInput`), word-width and memory-frontier
safety structures (`ClusterSafe`, `ClusterMemSafe`), slot-array framing (`SlotFrame`), and the
primitive `Memory.Prog` bit-packed slot accessors (`readBitProg`, `writeBitProg`, `readRemProg`,
`writeRemProg`) together with their realization, admissibility, cost, and semantic specifications.

## Main definitions

* `ClusterInput`, `ClusterInput.words`, `mkClusterInput`: 15-word runtime parameter record for
  cluster operations, its `WordEncoding` embedding, and concrete layout constructor.
* `ClusterSafe`, `ClusterMemSafe`: word-width and memory-frontier safety envelopes for
  `ClusterInput`.
* `SlotFrame`: memory-frame relation restricting updates to the four packed slot arrays
  `[fullBase base w w₀ n, base + space w w₀ n k)`.
* `BitArrayCfg`, `BitWriteArgs`, `RemWriteArgs`, `readBitProg`, `writeBitProg`, `readRemProg`,
  `writeRemProg`: named parameter records and `Memory.Prog` accessors for packed `1`-bit bitmaps
  and `f`-bit remainder arrays.

## Main results

* `quotBits_lt_w_of_fits_space`, `clusterSafe_mkClusterInput`, `ClusterSafe.fits_encode`:
  bit-width bounds and `WordEncoding` fit certificates for `mkClusterInput`.
* `realizes_readBit`, `realizes_writeBit`, `realizes_readRem`, `realizes_writeRem`:
  width-independent `Realizes .exact` certificates for the bit-packed accessors.
* `clientResult_readBit_mk`, `clientResult_readRem_mk`, `extractFilterState_writeFull_mk`,
  `extractFilterState_writeOcc_mk`, `extractFilterState_writeRunStart_mk`,
  `extractFilterState_writeRem_mk`, `slotFrame_writeFull_mk`, `slotFrame_writeOcc_mk`,
  `slotFrame_writeRunStart_mk`, `slotFrame_writeRem_mk`: semantic refinement and `SlotFrame`
  preservation for the primitive accessors.

## Implementation notes

* `ClusterSafe`, `ClusterMemSafe`, `SlotFrame`, and `BitWriteArgs.Safe` are `Prop`-valued
  structures with named fields so proofs avoid positional tuple projections.
* The primitive accessor programs (`readBitProg`, `writeBitProg`, `readRemProg`, `writeRemProg`)
  are `@[expose]`d so `realize` in downstream cluster phases can verify their memory operations
  directly when absorbing loop work.
* `memoryCost_bind'` is scoped via `attribute [local simp]` so it never leaks into the global
  `simp` set.
-/

public section

namespace Cslib.DataStructure.ApproximateMembership.QuotientFilter

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure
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

section MkClusterInputSimps

variable (base w w₀ n k : ℕ) (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k))
  (opTag : ℕ)

@[simp] theorem mkClusterInput_qVal :
    (mkClusterInput base w w₀ n k q r opTag).qVal = q.val := rfl

@[simp] theorem mkClusterInput_rVal :
    (mkClusterInput base w w₀ n k q r opTag).rVal = r.val := rfl

@[simp] theorem mkClusterInput_opTag :
    (mkClusterInput base w w₀ n k q r opTag).opTag = opTag := rfl

@[simp] theorem mkClusterInput_slotCap :
    (mkClusterInput base w w₀ n k q r opTag).slotCap = 2 ^ quotBits w₀ n := rfl

@[simp] theorem mkClusterInput_slotMask :
    (mkClusterInput base w w₀ n k q r opTag).slotMask = 2 ^ quotBits w₀ n - 1 := rfl

private theorem mkClusterInput_fullBase :
    (mkClusterInput base w w₀ n k q r opTag).fullBase = fullBase base w w₀ n := rfl

private theorem mkClusterInput_occBase :
    (mkClusterInput base w w₀ n k q r opTag).occBase = occBase base w w₀ n := rfl

private theorem mkClusterInput_runBase :
    (mkClusterInput base w w₀ n k q r opTag).runBase = runBase base w w₀ n := rfl

end MkClusterInputSimps

/-- Word-level safety envelope for `ClusterInput` at word width `w`. -/
structure ClusterSafe (w : ℕ) (d : ClusterInput) : Prop where
  /-- Word width is at least `1` (`1 < 2 ^ w`). -/
  one_lt_two_pow : 1 < 2 ^ w
  /-- Slot capacity is positive. -/
  cap_pos : 0 < d.slotCap
  /-- Target quotient lies below `slotCap`. -/
  q_lt : d.qVal < d.slotCap
  /-- Target remainder fits within `fMask`. -/
  r_le : d.rVal ≤ d.fMask
  /-- Operation tag lies below `4`. -/
  op_lt : d.opTag < 4
  /-- Slot capacity is at least `8`. -/
  cap_ge_eight : 8 ≤ d.slotCap
  /-- Twice the slot capacity fits in `2 ^ w`. -/
  two_cap_le : 2 * d.slotCap ≤ 2 ^ w
  /-- Slot mask is strictly below `slotCap`. -/
  mask_lt : d.slotMask < d.slotCap
  /-- Highest `isFull` word address fits in `w` bits. -/
  full_lt : d.fullBase + (d.slotMask >>> d.pBit) < 2 ^ w
  /-- Highest `isOcc` word address fits in `w` bits. -/
  occ_lt : d.occBase + (d.slotMask >>> d.pBit) < 2 ^ w
  /-- Highest `isRunStart` word address fits in `w` bits. -/
  run_lt : d.runBase + (d.slotMask >>> d.pBit) < 2 ^ w
  /-- Highest `remAt` word address fits in `w` bits. -/
  rem_lt : d.remBase + (d.slotMask >>> d.pRem) < 2 ^ w
  /-- Bitmap packing shift is below `w`. -/
  pBit_lt : d.pBit < w
  /-- Bitmap intra-word mask is below `w`. -/
  pBitMask_lt : d.pBitMask < w
  /-- Remainder packing shift is below `w`. -/
  pRem_lt : d.pRem < w
  /-- Remainder intra-word mask fits in `w` bits. -/
  pRemMask_lt : d.pRemMask < 2 ^ w
  /-- Remainder bit-width is below `w`. -/
  f_lt : d.f < w
  /-- Packed remainders per word do not exceed `w` bits. -/
  remPack_le : (d.pRemMask + 1) * d.f ≤ w
  /-- Remainder mask is strictly below `2 ^ f`. -/
  fMask_lt_f : d.fMask < 2 ^ d.f
  /-- Remainder mask fits in `w` bits. -/
  fMask_lt : d.fMask < 2 ^ w

theorem ClusterSafe.two_cap_lt {w : ℕ} {d : ClusterInput} (h : ClusterSafe w d) :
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
  wram_omega

/-- Upper-bound envelope asserting that all four packed slot arrays lie strictly below `bound`. -/
private structure SlotAddrBound (bound : ℕ) (d : ClusterInput) : Prop where
  full_lt : d.fullBase + (d.slotMask >>> d.pBit) < bound
  occ_lt : d.occBase + (d.slotMask >>> d.pBit) < bound
  run_lt : d.runBase + (d.slotMask >>> d.pBit) < bound
  rem_lt : d.remBase + (d.slotMask >>> d.pRem) < bound

private theorem mkClusterInput_slotAddr_lt {base w w₀ n k bound : ℕ}
    (hsp : base + space w w₀ n k ≤ bound)
    (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k)) (opTag : ℕ) :
    SlotAddrBound bound (mkClusterInput base w w₀ n k q r opTag) := by
  let b := quotBits w₀ n
  let maxSlot : Fin (2 ^ b) := ⟨2 ^ b - 1, Nat.sub_lt (Nat.two_pow_pos b) one_pos⟩
  have hbit : (2 ^ b - 1) >>> slotPackShift b 1 w < packedWords b 1 w :=
    shiftRight_lt_packedWords b 1 w maxSlot
  have hrem : (2 ^ b - 1) >>> slotPackShift b (remBits w₀ k) w <
      packedWords b (remBits w₀ k) w :=
    shiftRight_lt_packedWords b (remBits w₀ k) w maxSlot
  have hremEnd : remBase base w w₀ n + packedWords (quotBits w₀ n) (remBits w₀ k) w ≤ bound := by
    rwa [remBase_add_packedWords_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [b, mkClusterInput, remBase, runBase, occBase] at hbit hrem hremEnd ⊢
    omega

/-- Every `mkClusterInput` record satisfies `ClusterSafe w` once `0 < w₀`, `2 * w₀ ≤ w`,
`Fits w (base + space w w₀ n k)`, and `opTag < 4`. -/
theorem clusterSafe_mkClusterInput {base w w₀ n k : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hfit : Fits w (base + space w w₀ n k))
    (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k))
    {opTag : ℕ} (hop : opTag < 4) :
    ClusterSafe w (mkClusterInput base w w₀ n k q r opTag) := by
  -- Phase 1: derive bit-width, packing, and address-range bounds.
  have hb_lt := quotBits_lt_w_of_fits_space hw₀ hw hfit
  have hf_pos := remBits_pos (k := k) hw₀
  have hfw₀ := remBits_le_w₀ w₀ k
  have hpow_b : 0 < 2 ^ quotBits w₀ n := Nat.two_pow_pos _
  have hpow_f : 0 < 2 ^ remBits w₀ k := Nat.two_pow_pos _
  have h8 : 8 ≤ 2 ^ quotBits w₀ n := Nat.pow_le_pow_right two_pos (three_le_quotBits w₀ n)
  have h2cap : 2 * 2 ^ quotBits w₀ n ≤ 2 ^ w := by
    simpa only [pow_succ'] using Nat.pow_le_pow_right two_pos hb_lt
  have haddr := mkClusterInput_slotAddr_lt hfit.le q r opTag
  have hpBit_le : slotPackShift (quotBits w₀ n) 1 w ≤ quotBits w₀ n := min_le_left _ _
  have hpRem_le :
      slotPackShift (quotBits w₀ n) (remBits w₀ k) w ≤ quotBits w₀ n := min_le_left _ _
  have hpBit_pow := two_pow_slotPackShift_mul_le (b := quotBits w₀ n) (w := w) one_pos (by omega)
  have hpRem_mul := two_pow_slotPackShift_mul_le (b := quotBits w₀ n) (w := w) hf_pos (by omega)
  have hpow_pRem : 0 < 2 ^ slotPackShift (quotBits w₀ n) (remBits w₀ k) w := Nat.two_pow_pos _
  have hpow_pRem_le := Nat.pow_le_pow_right two_pos hpRem_le
  have hpow_f_le := Nat.pow_le_pow_right two_pos hfw₀
  have hpow_w₀_lt := Nat.pow_lt_pow_right one_lt_two (by omega : w₀ < w)
  -- Phase 2: assemble all `ClusterSafe` fields.
  refine ⟨by omega, hpow_b, q.isLt, Nat.le_sub_one_of_lt r.isLt, hop, h8, h2cap,
    Nat.sub_lt hpow_b one_pos, haddr.full_lt, haddr.occ_lt, haddr.run_lt, haddr.rem_lt,
    ?_, ?_, ?_, ?_, ?_, ?_, Nat.sub_lt hpow_f one_pos, ?_⟩
  · exact lt_of_le_of_lt hpBit_le hb_lt
  · dsimp only [mkClusterInput]
    omega
  · exact lt_of_le_of_lt hpRem_le hb_lt
  · dsimp only [mkClusterInput]
    omega
  · exact lt_of_le_of_lt hfw₀ (by omega)
  · change (2 ^ slotPackShift _ _ w - 1 + 1) * remBits w₀ k ≤ w
    rw [Nat.sub_add_cancel hpow_pRem]
    omega
  · dsimp only [mkClusterInput]
    omega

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

/-- Cluster extent `(o, a, ℓ)` around target quotient `q`: cluster start slot `o`, backward
offset `a = backLen`, and total cluster length `ℓ = clusterLen`. -/
@[ext] structure ClusterExtent where
  /-- Cluster start slot `o`. -/
  o : ℕ
  /-- Backward offset `a = backLen` of target quotient within the cluster. -/
  a : ℕ
  /-- Total cluster length `ℓ = clusterLen`. -/
  ℓ : ℕ

/-- The word layout of a `ClusterExtent`. -/
@[expose] def ClusterExtent.equiv : ClusterExtent ≃ ℕ × (ℕ × ℕ) where
  toFun e := (e.o, (e.a, e.ℓ))
  invFun := fun (o, (a, ℓ)) => ⟨o, a, ℓ⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ClusterExtent := .ofEquiv ClusterExtent.equiv

/-- Structural bounds on a discovered `ClusterExtent` relative to `d : ClusterInput`. -/
structure ClusterExtent.Bounds (d : ClusterInput) (ext : ClusterExtent) : Prop where
  /-- Cluster start slot lies below `slotCap`. -/
  o_lt : ext.o < d.slotCap
  /-- Backward offset does not exceed total cluster length. -/
  a_le_len : ext.a ≤ ext.ℓ
  /-- Total cluster length does not exceed `slotCap`. -/
  len_le_cap : ext.ℓ ≤ d.slotCap

/-! ## Section 2: Memory-frontier safety (`ClusterMemSafe`) and slot framing (`SlotFrame`) -/

/-- State-side safety predicate for `clusterOpProg`: memory is well-formed at width `w` and all
four slot arrays lie below `s.frontier`. -/
structure ClusterMemSafe (w : ℕ) (d : ClusterInput) (s : Memory.State) : Prop where
  /-- Memory state is well-formed at width `w`. -/
  wellFormed : Memory.WellFormed w s
  /-- Highest `isFull` word address lies below `s.frontier`. -/
  full_lt : d.fullBase + (d.slotMask >>> d.pBit) < s.frontier
  /-- Highest `isOcc` word address lies below `s.frontier`. -/
  occ_lt : d.occBase + (d.slotMask >>> d.pBit) < s.frontier
  /-- Highest `isRunStart` word address lies below `s.frontier`. -/
  run_lt : d.runBase + (d.slotMask >>> d.pBit) < s.frontier
  /-- Highest `remAt` word address lies below `s.frontier`. -/
  rem_lt : d.remBase + (d.slotMask >>> d.pRem) < s.frontier

/-- `mkClusterInput` satisfies `ClusterMemSafe` once memory is well-formed and the frontier covers
`base + space w w₀ n k`. -/
theorem clusterMemSafe_mkClusterInput {base w w₀ n k : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hfront : base + space w w₀ n k ≤ s.frontier)
    (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k)) (opTag : ℕ) :
    ClusterMemSafe w (mkClusterInput base w w₀ n k q r opTag) s :=
  have haddr := mkClusterInput_slotAddr_lt hfront q r opTag
  ⟨hwf, haddr.full_lt, haddr.occ_lt, haddr.run_lt, haddr.rem_lt⟩

/-- Any valid `Memory.Prog` execution preserves `ClusterMemSafe`. -/
private theorem clusterMemSafe_clientState {α : Type} {w : ℕ} {d : ClusterInput} {s : Memory.State}
    (hms : ClusterMemSafe w d s) {p : Memory.Prog α}
    (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p)) :
    ClusterMemSafe w d ((Memory.spec 0).clientState s p) :=
  have hle := Memory.frontier_le_clientState (w := 0) s p
  ⟨Cslib.WordRAM.Realization.wellFormed_clientState hms.wellFormed hv,
    hms.full_lt.trans_le hle, hms.occ_lt.trans_le hle,
    hms.run_lt.trans_le hle, hms.rem_lt.trans_le hle⟩

instance instMonotoneMemInv_clusterMemSafe (w : ℕ) (d : ClusterInput) :
    MonotoneMemInv w (ClusterMemSafe w d) :=
  ⟨fun hms hv => clusterMemSafe_clientState hms hv⟩

/-- `SlotFrame base w w₀ n k s₁ s₂` states that `s₂` preserves `s₁.frontier` and modifies `mem`
only within the four packed slot arrays `[fullBase base w w₀ n, base + space w w₀ n k)`. -/
structure SlotFrame (base w w₀ n k : ℕ) (s₁ s₂ : Memory.State) : Prop where
  /-- Allocation frontier is preserved. -/
  frontier_eq : s₂.frontier = s₁.frontier
  /-- Memory outside `[fullBase base w w₀ n, base + space w w₀ n k)` is unchanged. -/
  mem_eq : ∀ a, (a < fullBase base w w₀ n ∨ base + space w w₀ n k ≤ a) → s₂.mem a = s₁.mem a

theorem SlotFrame.refl (base w w₀ n k : ℕ) (s : Memory.State) :
    SlotFrame base w w₀ n k s s :=
  ⟨rfl, fun _ _ => rfl⟩

theorem SlotFrame.trans {base w w₀ n k : ℕ} {s₁ s₂ s₃ : Memory.State}
    (h₁₂ : SlotFrame base w w₀ n k s₁ s₂) (h₂₃ : SlotFrame base w w₀ n k s₂ s₃) :
    SlotFrame base w w₀ n k s₁ s₃ :=
  ⟨h₂₃.frontier_eq.trans h₁₂.frontier_eq,
    fun a ha => (h₂₃.mem_eq a ha).trans (h₁₂.mem_eq a ha)⟩

/-! ## Section 3: Bit-packed accessor records and programs -/

private theorem masked_addr_lt {base idx mask sh bound : ℕ}
    (h : base + (mask >>> sh) < bound) :
    base + ((idx &&& mask) >>> sh) < bound := by
  have h1 : (idx &&& mask) >>> sh ≤ mask >>> sh := by
    simp only [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right Nat.and_le_right
  omega

/-- Configuration of a packed `1`-bit bitmap: base word address, cyclic slot mask, packing shift,
and intra-word bit-index mask. -/
@[ext] structure BitArrayCfg where
  /-- Base word address of the bitmap. -/
  arrBase : ℕ
  /-- Cyclic slot bitmask `2 ^ b - 1`. -/
  slotMask : ℕ
  /-- Log₂ packing factor `slotPackShift b 1 w`. -/
  pBit : ℕ
  /-- Intra-word bit-index mask `2 ^ pBit - 1`. -/
  pBitMask : ℕ

/-- The word layout of a `BitArrayCfg`. -/
@[expose] def BitArrayCfg.equiv : BitArrayCfg ≃ (ℕ × ℕ) × (ℕ × ℕ) where
  toFun c := ((c.arrBase, c.slotMask), (c.pBit, c.pBitMask))
  invFun := fun ((arrBase, slotMask), (pBit, pBitMask)) => ⟨arrBase, slotMask, pBit, pBitMask⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding BitArrayCfg := .ofEquiv BitArrayCfg.equiv

/-- Construct the `BitArrayCfg` for bitmap base `arrBase` from a `ClusterInput`. -/
abbrev bitCfg (arrBase : ℕ) (d : ClusterInput) : BitArrayCfg :=
  ⟨arrBase, d.slotMask, d.pBit, d.pBitMask⟩

/-- Arguments for writing a single bit into a packed `1`-bit bitmap. -/
@[ext] structure BitWriteArgs where
  /-- Target bitmap configuration. -/
  cfg : BitArrayCfg
  /-- Unmasked cyclic slot index. -/
  slot : ℕ
  /-- Bit value to write (`0` or `1`). -/
  bit : ℕ

/-- The word layout of `BitWriteArgs`. -/
@[expose] def BitWriteArgs.equiv : BitWriteArgs ≃ BitArrayCfg × (ℕ × ℕ) where
  toFun a := (a.cfg, (a.slot, a.bit))
  invFun := fun (cfg, (slot, bit)) => ⟨cfg, slot, bit⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding BitWriteArgs := .ofEquiv BitWriteArgs.equiv

/-- Safety envelope for `writeBitProg` at word width `w`. -/
structure BitWriteArgs.Safe (w : ℕ) (x : BitWriteArgs) : Prop where
  /-- Word width is at least `1` (`1 < 2 ^ w`). -/
  one_lt_two_pow : 1 < 2 ^ w
  /-- Highest bitmap word address fits in `w` bits. -/
  addr_lt : x.cfg.arrBase + (x.cfg.slotMask >>> x.cfg.pBit) < 2 ^ w
  /-- Intra-word bit shift mask is strictly below `w`. -/
  pBitMask_lt : x.cfg.pBitMask < w
  /-- Written bit is strictly below `2`. -/
  bit_lt : x.bit < 2

/-- Arguments for writing an `f`-bit remainder entry into `d.remBase`. -/
@[ext] structure RemWriteArgs where
  /-- Cluster input parameters. -/
  d : ClusterInput
  /-- Unmasked cyclic slot index. -/
  slot : ℕ
  /-- Remainder value to write (`≤ d.fMask`). -/
  val : ℕ

/-- The word layout of `RemWriteArgs`. -/
@[expose] def RemWriteArgs.equiv : RemWriteArgs ≃ ClusterInput × (ℕ × ℕ) where
  toFun a := (a.d, (a.slot, a.val))
  invFun := fun (d, (slot, val)) => ⟨d, slot, val⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding RemWriteArgs := .ofEquiv RemWriteArgs.equiv

/-- Read one bit at cyclic slot `x.2 &&& x.1.slotMask` from a packed `1`-bit bitmap. -/
@[expose] def readBitProg (x : BitArrayCfg × ℕ) : Memory.Prog ℕ := do
  let idx := x.2 &&& x.1.slotMask
  let wVal ← Memory.read (x.1.arrBase + (idx >>> x.1.pBit))
  pure ((wVal >>> (idx &&& x.1.pBitMask)) &&& 1)

/-- Width-independent realization of `readBitProg`. -/
theorem realizes_readBit :
    Realizes .exact readBitProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => 1 < 2 ^ w ∧ x.1.arrBase + (x.1.slotMask >>> x.1.pBit) < 2 ^ w)
      (fun _ _ => 0) := by
  realize
  · exact masked_addr_lt h.2
  · exact h.1

/-- Write one bit `x.bit < 2` at cyclic slot `x.slot &&& x.cfg.slotMask` in a packed `1`-bit
bitmap. -/
@[expose] def writeBitProg (x : BitWriteArgs) : Memory.Prog Unit := do
  let idx := x.slot &&& x.cfg.slotMask
  let addr := x.cfg.arrBase + (idx >>> x.cfg.pBit)
  let sh := idx &&& x.cfg.pBitMask
  let oldWord ← Memory.read addr
  let oldBit := (oldWord >>> sh) &&& 1
  let newWord := oldWord ^^^ ((oldBit ^^^ x.bit) <<< sh)
  Memory.write addr newWord

/-- Width-independent realization of `writeBitProg`. -/
theorem realizes_writeBit :
    Realizes .exact writeBitProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => x.Safe w) (fun _ _ => 0) := by
  realize
  · exact masked_addr_lt h.addr_lt
  · fits [(Nat.and_le_right (n := d.slot &&& d.cfg.slotMask)).trans_lt h.pBitMask_lt,
      show d.bit < 2 ^ 1 from h.bit_lt]
  · fits [(Nat.and_le_right (n := d.slot &&& d.cfg.slotMask)).trans_lt h.pBitMask_lt,
      show d.bit < 2 ^ 1 from h.bit_lt]
  · exact h.one_lt_two_pow

private theorem rem_sh_add_le (idx : ℕ) {w mask f : ℕ} (hm : (mask + 1) * f ≤ w) :
    (idx &&& mask) * f + f ≤ w := by
  stride_omega [Nat.and_le_right (n := idx) (m := mask), Nat.add_one_mul mask f]

/-- Read an `f`-bit remainder entry from `x.1.remBase` at slot index `x.2 &&& x.1.slotMask`. -/
@[expose] def readRemProg (x : ClusterInput × ℕ) : Memory.Prog ℕ := do
  let idx := x.2 &&& x.1.slotMask
  let wVal ← Memory.read (x.1.remBase + (idx >>> x.1.pRem))
  pure ((wVal >>> ((idx &&& x.1.pRemMask) * x.1.f)) &&& x.1.fMask)

/-- Width-independent realization of `readRemProg`. -/
theorem realizes_readRem :
    Realizes .exact readRemProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1) (fun _ _ => 0) := by
  realize
  · exact masked_addr_lt h.rem_lt
  · fits [h.f_lt, rem_sh_add_le (d.2 &&& d.1.slotMask) h.remPack_le]

/-- Write an `f`-bit remainder entry `x.val ≤ x.d.fMask` into `x.d.remBase` at
`x.slot &&& x.d.slotMask`. -/
@[expose] def writeRemProg (x : RemWriteArgs) : Memory.Prog Unit := do
  let idx := x.slot &&& x.d.slotMask
  let addr := x.d.remBase + (idx >>> x.d.pRem)
  let sh := (idx &&& x.d.pRemMask) * x.d.f
  let oldWord ← Memory.read addr
  let oldLimb := (oldWord >>> sh) &&& x.d.fMask
  let newWord := oldWord ^^^ ((oldLimb ^^^ x.val) <<< sh)
  Memory.write addr newWord

/-- Width-independent realization of `writeRemProg`. -/
theorem realizes_writeRem :
    Realizes .exact writeRemProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.d ∧ x.val ≤ x.d.fMask) (fun _ _ => 0) := by
  realize
  · exact masked_addr_lt h.1.rem_lt
  · fits [h.1.f_lt, rem_sh_add_le (d.slot &&& d.d.slotMask) h.1.remPack_le, h.1.fMask_lt_f, h.2]
  · fits [h.1.f_lt, rem_sh_add_le (d.slot &&& d.d.slotMask) h.1.remPack_le, h.1.fMask_lt_f, h.2]
  · fits [h.1.f_lt, rem_sh_add_le (d.slot &&& d.d.slotMask) h.1.remPack_le]

theorem clientState_readBit (s : Memory.State) (x : BitArrayCfg × ℕ) :
    (Memory.spec 0).clientState s (readBitProg x) = s := by rfl

theorem clientResult_readBit_le (s : Memory.State) (x : BitArrayCfg × ℕ) :
    (Memory.spec 0).clientResult s (readBitProg x) ≤ 1 := by
  exact Nat.and_le_right

theorem clientResult_readRem_le (s : Memory.State) (x : ClusterInput × ℕ) :
    (Memory.spec 0).clientResult s (readRemProg x) ≤ x.1.fMask := by
  exact Nat.and_le_right

theorem clientState_readRem (s : Memory.State) (x : ClusterInput × ℕ) :
    (Memory.spec 0).clientState s (readRemProg x) = s := by rfl

/-! ## Section 4: Accessor admissibility (`ValidHistory`) and `memoryCost` -/

section ValidHistory

variable {w : ℕ} {s : Memory.State} {d : ClusterInput}

private theorem validHistory_readBit {cfg : BitArrayCfg} {slot : ℕ}
    (harr : cfg.arrBase + (cfg.slotMask >>> cfg.pBit) < s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readBitProg (cfg, slot))) :=
  ⟨masked_addr_lt harr, trivial⟩

theorem validHistory_readFull {slot : ℕ} (hms : ClusterMemSafe w d s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readBitProg (bitCfg d.fullBase d, slot))) :=
  validHistory_readBit hms.full_lt

theorem validHistory_readOcc {slot : ℕ} (hms : ClusterMemSafe w d s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readBitProg (bitCfg d.occBase d, slot))) :=
  validHistory_readBit hms.occ_lt

theorem validHistory_readRunStart {slot : ℕ} (hms : ClusterMemSafe w d s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readBitProg (bitCfg d.runBase d, slot))) :=
  validHistory_readBit hms.run_lt

theorem validHistory_readRem {x : ClusterInput × ℕ} (hms : ClusterMemSafe w x.1 s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (readRemProg x)) :=
  ⟨masked_addr_lt hms.rem_lt, trivial⟩

private theorem validHistory_writeBit {arr slot val : ℕ}
    (hcs : ClusterSafe w d) (hwf : Memory.WellFormed w s)
    (harr : arr + (d.slotMask >>> d.pBit) < s.frontier) (hbit : val < 2) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (writeBitProg ⟨bitCfg arr d, slot, val⟩)) := by
  dsimp only [writeBitProg, bitCfg]
  have hlt := masked_addr_lt (idx := slot) harr
  exact ⟨hlt, ⟨hlt, by
    fits [(Nat.and_le_right (n := slot &&& d.slotMask)).trans_lt hcs.pBitMask_lt,
      show val < 2 ^ 1 from hbit]⟩, trivial⟩

theorem validHistory_writeFull {slot val : ℕ}
    (hcs : ClusterSafe w d) (hms : ClusterMemSafe w d s) (hbit : val < 2) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (writeBitProg ⟨bitCfg d.fullBase d, slot, val⟩)) :=
  validHistory_writeBit hcs hms.wellFormed hms.full_lt hbit

theorem validHistory_writeOcc {slot val : ℕ}
    (hcs : ClusterSafe w d) (hms : ClusterMemSafe w d s) (hbit : val < 2) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (writeBitProg ⟨bitCfg d.occBase d, slot, val⟩)) :=
  validHistory_writeBit hcs hms.wellFormed hms.occ_lt hbit

theorem validHistory_writeRunStart {slot val : ℕ}
    (hcs : ClusterSafe w d) (hms : ClusterMemSafe w d s) (hbit : val < 2) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (writeBitProg ⟨bitCfg d.runBase d, slot, val⟩)) :=
  validHistory_writeBit hcs hms.wellFormed hms.run_lt hbit

theorem validHistory_writeRem {x : RemWriteArgs}
    (hcs : ClusterSafe w x.d) (hms : ClusterMemSafe w x.d s) (hval : x.val ≤ x.d.fMask) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (writeRemProg x)) := by
  rcases x with ⟨d, slot, val⟩
  dsimp only [writeRemProg] at hcs hval ⊢
  have hlt := masked_addr_lt (idx := slot) hms.rem_lt
  have := hms.wellFormed
  exact ⟨hlt, ⟨hlt, by fits [rem_sh_add_le (slot &&& d.slotMask) hcs.remPack_le,
    hcs.fMask_lt_f, hval]⟩, trivial⟩

end ValidHistory

@[simp] theorem memoryCost_readBit (x : BitArrayCfg × ℕ) (s : Memory.State) :
    memoryCost (readBitProg x) s = 1 := by rfl

@[simp] theorem memoryCost_readRem (x : ClusterInput × ℕ) (s : Memory.State) :
    memoryCost (readRemProg x) s = 1 := by rfl

@[simp] theorem memoryCost_writeBit (x : BitWriteArgs) (s : Memory.State) :
    memoryCost (writeBitProg x) s = 2 := by rfl

@[simp] theorem memoryCost_writeRem (x : RemWriteArgs) (s : Memory.State) :
    memoryCost (writeRemProg x) s = 2 := by rfl

/-! ## Section 5: Cyclic slot masking and accessor semantic specifications -/

/-- Cyclic slot `⟨idx &&& (2 ^ b - 1), _⟩ : Fin (2 ^ b)`. -/
def maskedSlot (b idx : ℕ) : Fin (2 ^ b) :=
  ⟨idx &&& (2 ^ b - 1), Nat.and_lt_two_pow idx (Nat.sub_lt (Nat.two_pow_pos b) one_pos)⟩

@[simp] theorem maskedSlot_val (b idx : ℕ) :
    (maskedSlot b idx).val = idx &&& (2 ^ b - 1) := by rfl

@[simp] theorem maskedSlot_fin {b : ℕ} (q : Fin (2 ^ b)) :
    maskedSlot b q.val = q := by
  ext
  simp [maskedSlot, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt q.isLt]

theorem maskedSlot_probeSlot {b : ℕ} (o : Fin (2 ^ b)) (m : ℕ) :
    maskedSlot b (o.val + m) = probeSlot b o m := by
  ext
  exact add_and_eq_probeSlot_val o m

theorem maskedSlot_backSlot {b : ℕ} (q : Fin (2 ^ b)) {a : ℕ} (ha : a ≤ 2 ^ b) :
    maskedSlot b (q.val + 2 ^ b - a) = backSlot b q a := by
  ext
  exact add_sub_and_eq_backSlot_val q ha

private theorem readBit_eq_toNat (arrBase b w : ℕ) (mem : ℕ → ℕ) (idx : ℕ) :
    (mem (arrBase + ((idx &&& (2 ^ b - 1)) >>> slotPackShift b 1 w)) >>>
      ((idx &&& (2 ^ b - 1)) &&& (2 ^ slotPackShift b 1 w - 1))) &&& 1 =
      (extractBit arrBase b w mem (maskedSlot b idx)).toNat := by
  rw [← extractPacked_one_val_eq_toNat arrBase b w mem (maskedSlot b idx)]
  change _ = Cslib.Probability.getLimb 1 _ _
  dsimp only [Cslib.Probability.getLimb]
  rw [mul_one]
  rfl

section AccessorSpecs

variable (base w w₀ n k : ℕ) (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k))
  (opTag : ℕ) (s : Memory.State)

theorem clientResult_readBit_mk (arrBase idx : ℕ) :
    (Memory.spec 0).clientResult s
      (readBitProg (bitCfg arrBase (mkClusterInput base w w₀ n k q r opTag), idx)) =
      (extractBit arrBase (quotBits w₀ n) w s.mem (maskedSlot (quotBits w₀ n) idx)).toNat := by
  exact readBit_eq_toNat arrBase (quotBits w₀ n) w s.mem idx

theorem clientResult_readRem_mk (idx : ℕ) :
    (Memory.spec 0).clientResult s
      (readRemProg (mkClusterInput base w w₀ n k q r opTag, idx)) =
      ((extractFilterState base w w₀ n k s.mem).remAt
        (maskedSlot (quotBits w₀ n) idx)).val := by rfl

private theorem mem_clientState_writeBit_mk (arrBase idx : ℕ) (bval : Bool) :
    ((Memory.spec 0).clientState s
      (writeBitProg ⟨bitCfg arrBase (mkClusterInput base w w₀ n k q r opTag),
        idx, bval.toNat⟩)).mem =
      writeBitMem arrBase (quotBits w₀ n) w s.mem (maskedSlot (quotBits w₀ n) idx) bval := by
  dsimp only [writeBitProg, bitCfg, mkClusterInput, writeBitMem, writePackedMem, maskedSlot]
  simp only [mul_one]
  rfl

private theorem mem_clientState_writeRem_mk (idx val : ℕ) :
    ((Memory.spec 0).clientState s
      (writeRemProg ⟨mkClusterInput base w w₀ n k q r opTag, idx, val⟩)).mem =
      writePackedMem (remBase base w w₀ n) (quotBits w₀ n) (remBits w₀ k) w s.mem
        (maskedSlot (quotBits w₀ n) idx) val := by rfl

theorem extractFilterState_writeFull_mk (idx : ℕ) (bval : Bool) :
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (writeBitProg ⟨bitCfg (mkClusterInput base w w₀ n k q r opTag).fullBase
          (mkClusterInput base w w₀ n k q r opTag), idx, bval.toNat⟩)).mem =
      (extractFilterState base w w₀ n k s.mem).setFull
        (maskedSlot (quotBits w₀ n) idx) bval := by
  rw [mem_clientState_writeBit_mk, mkClusterInput_fullBase, extractFilterState_writeFull]

theorem extractFilterState_writeOcc_mk (idx : ℕ) (bval : Bool) :
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (writeBitProg ⟨bitCfg (mkClusterInput base w w₀ n k q r opTag).occBase
          (mkClusterInput base w w₀ n k q r opTag), idx, bval.toNat⟩)).mem =
      (extractFilterState base w w₀ n k s.mem).setOcc
        (maskedSlot (quotBits w₀ n) idx) bval := by
  rw [mem_clientState_writeBit_mk, mkClusterInput_occBase, extractFilterState_writeOcc]

theorem extractFilterState_writeRunStart_mk (idx : ℕ) (bval : Bool) :
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (writeBitProg ⟨bitCfg (mkClusterInput base w w₀ n k q r opTag).runBase
          (mkClusterInput base w w₀ n k q r opTag), idx, bval.toNat⟩)).mem =
      (extractFilterState base w w₀ n k s.mem).setRunStart
        (maskedSlot (quotBits w₀ n) idx) bval := by
  rw [mem_clientState_writeBit_mk, mkClusterInput_runBase, extractFilterState_writeRunStart]

theorem extractFilterState_writeRem_mk (idx : ℕ) (r' : Fin (2 ^ remBits w₀ k)) :
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (writeRemProg ⟨mkClusterInput base w w₀ n k q r opTag, idx, r'.val⟩)).mem =
      (extractFilterState base w w₀ n k s.mem).setRem
        (maskedSlot (quotBits w₀ n) idx) r' := by
  rw [mem_clientState_writeRem_mk, extractFilterState_writeRem]

theorem slotFrame_writeRem_mk (idx val : ℕ) :
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (writeRemProg ⟨mkClusterInput base w w₀ n k q r opTag, idx, val⟩)) := by
  refine ⟨rfl, fun a ha => ?_⟩
  rw [mem_clientState_writeRem_mk]
  have hhi := (remBase_add_packedWords_eq base w w₀ n k).le
  exact writePackedMem_outside _ _ _ _ _ _ _ (by wram_omega)

end AccessorSpecs

private theorem slotFrame_of_writePackedMem {base w w₀ n k : ℕ}
    (arrBase d : ℕ) (q : Fin (2 ^ quotBits w₀ n)) (val : ℕ) {s s' : Memory.State}
    (hf : s'.frontier = s.frontier)
    (hm : s'.mem = writePackedMem arrBase (quotBits w₀ n) d w s.mem q val)
    (hlo : fullBase base w w₀ n ≤ arrBase)
    (hhi : arrBase + packedWords (quotBits w₀ n) d w ≤ base + space w w₀ n k) :
    SlotFrame base w w₀ n k s s' :=
  ⟨hf, fun a ha => hm ▸ writePackedMem_outside _ _ _ _ _ _ _ (by omega)⟩

private theorem slotFrame_writeBit_mk {base w w₀ n k : ℕ} (arrBase : ℕ)
    (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k)) (opTag : ℕ)
    (s : Memory.State) (idx val : ℕ)
    (hlo : fullBase base w w₀ n ≤ arrBase)
    (hhi : arrBase + packedWords (quotBits w₀ n) 1 w ≤ base + space w w₀ n k) :
    SlotFrame base w w₀ n k s ((Memory.spec 0).clientState s
      (writeBitProg ⟨bitCfg arrBase (mkClusterInput base w w₀ n k q r opTag), idx, val⟩)) := by
  refine slotFrame_of_writePackedMem arrBase 1 (maskedSlot (quotBits w₀ n) idx) val rfl ?_ hlo hhi
  dsimp only [writeBitProg, bitCfg, mkClusterInput, writePackedMem, maskedSlot]
  simp only [mul_one]
  rfl

section SlotFrameBitSpecs

variable (base w w₀ n k : ℕ) (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k))
  (opTag : ℕ) (s : Memory.State)

theorem slotFrame_writeFull_mk (idx val : ℕ) :
    SlotFrame base w w₀ n k s ((Memory.spec 0).clientState s
      (writeBitProg ⟨bitCfg (mkClusterInput base w w₀ n k q r opTag).fullBase
        (mkClusterInput base w w₀ n k q r opTag), idx, val⟩)) :=
  slotFrame_writeBit_mk (fullBase base w w₀ n) q r opTag s idx val le_rfl
    (by wram_omega [remBase_add_packedWords_eq base w w₀ n k])

theorem slotFrame_writeOcc_mk (idx val : ℕ) :
    SlotFrame base w w₀ n k s ((Memory.spec 0).clientState s
      (writeBitProg ⟨bitCfg (mkClusterInput base w w₀ n k q r opTag).occBase
        (mkClusterInput base w w₀ n k q r opTag), idx, val⟩)) :=
  slotFrame_writeBit_mk (occBase base w w₀ n) q r opTag s idx val (by wram_omega)
    (by wram_omega [remBase_add_packedWords_eq base w w₀ n k])

theorem slotFrame_writeRunStart_mk (idx val : ℕ) :
    SlotFrame base w w₀ n k s ((Memory.spec 0).clientState s
      (writeBitProg ⟨bitCfg (mkClusterInput base w w₀ n k q r opTag).runBase
        (mkClusterInput base w w₀ n k q r opTag), idx, val⟩)) :=
  slotFrame_writeBit_mk (runBase base w w₀ n) q r opTag s idx val (by wram_omega)
    (by wram_omega [remBase_add_packedWords_eq base w w₀ n k])

end SlotFrameBitSpecs

end Cslib.DataStructure.ApproximateMembership.QuotientFilter
