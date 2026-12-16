/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.LevelTabsProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg.Env
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRead
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Z2PoolProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg -- shake: keep
import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Init
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Large-Regime Physical-Slot `EncodedKey` Reconstruction and `O(1)` Match Checking

This module provides the runtime context (`SlotPayloadCtx`, bundling `FRTablesParams`,
`SlotRouterCtx`, `VarBitArray` dimensions `SlotVBADims`, and primary layout offsets
`SlotArrayOffsets`), together with `O(1)` physical-slot `EncodedKey` reconstruction
(`readSlotEKGenProg`) and `O(1)` key-match verification without inverse permutation
(`checkSlotMatchGenProg`) for the large-capacity quotiented `k`-kick tree
([BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`, Sections 5.1–5.3), without
assuming a specific layout constructor.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotVBADims`, `slotVBADimsWords`,
  `SlotArrayOffsets`, `slotArrayOffsetsWords`, `SlotPayloadCtx`, `slotPayloadCtxWords`: compact
  `26`-word payload-access context and left-associated register encodings, with projections `.ltp`,
  `.coVBA`, `.sPrefVBA`, and `.offVBA`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotPayloadEnv`, `SlotPayloadPre`: word-size
  safety envelope and frontier-bounded precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.reconstructZ1SPref`, `slotRecordAt`: pure
  Zone-1 `sPref` reconstruction and physical-slot `(EncodedKey, val)` extraction.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotReadOut`, `slotReadOutWords`,
  `SlotReadOut.ofRecord`, `SlotMatchInput`, `slotMatchInputWords`: register-encoded output and
  key-match input records.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.readSlotEKGenProg`,
  `checkSlotMatchGenProg`: non-exposed irreducible `O(1)` Word-RAM slot reconstruction and match
  checking subroutines (`cost ≤ 32`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.reconstructZ1SPref_eq`: exact recovery of
  `P.preferredSlot hx` from intra-cubby slot `r`, depth-gated bin size, and in-bin offset.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_readSlotEKGen`,
  `realizesBounded_checkSlotMatchGen`: uniform parameter-free `RealizesBounded .exact`
  (`¬ReadsWidth`) certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.readSlotEKGenProg_framedTriple`,
  `checkSlotMatchGenProg_framedTriple`: read-only `Memory.FramedTriple` specifications (`∅` frame,
  `cost ≤ 32`) matching `slotRecordAt`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians

/-! ### 1. Runtime context, safety envelope, and pure `slotRecordAt` extraction -/

/-- Auxiliary `VarBitArray` dimensions `(cPerFac, coDepthG, baseG, maxPages)` for
`SlotPayloadCtx`. -/
structure SlotVBADims where
  /-- Cubbies per facility `cubbiesPerFac n_max`. -/
  cPerFac : ℕ
  /-- Co-depth sub-chunk size `cubbyCoDepthG ell`. -/
  coDepthG : ℕ
  /-- General sub-chunk entry count for `SlotOffset` and `Bucket`. -/
  baseG : ℕ
  /-- Slice page limit `vbaSlicePages p ell`. -/
  maxPages : ℕ
deriving Repr, DecidableEq

/-- Explicit 4-word register encoding of `SlotVBADims`. -/
word_enc_structure slotVBADimsWords : SlotVBADims where
  cPerFac : wordWords,
  coDepthG : wordWords,
  baseG : wordWords,
  maxPages : wordWords

instance : WordEncoding SlotVBADims := ⟨4, slotVBADimsWords⟩

/-- Primary layout offsets and widths `(offQuot, quotBits, offVal, valBits, offOcc, offMeta)` for
`SlotPayloadCtx`. -/
structure SlotArrayOffsets where
  /-- Word offset `offQuot p`. -/
  offQuot : ℕ
  /-- Quotient bit width `quotBits p = fullQuotBits U n_max`. -/
  quotBits : ℕ
  /-- Word offset `offVal p`. -/
  offVal : ℕ
  /-- Value bit width `valBits V`. -/
  valBits : ℕ
  /-- Word offset `offOcc p`. -/
  offOcc : ℕ
  /-- Word offset `offMeta p`. -/
  offMeta : ℕ
deriving Repr, DecidableEq

/-- Explicit 6-word register encoding of `SlotArrayOffsets`. -/
word_enc_structure slotArrayOffsetsWords : SlotArrayOffsets where
  offQuot : wordWords,
  quotBits : wordWords,
  offVal : wordWords,
  valBits : wordWords,
  offOcc : wordWords,
  offMeta : wordWords

instance : WordEncoding SlotArrayOffsets := ⟨6, slotArrayOffsetsWords⟩

/-- Unified runtime context for physical-slot payload access and all three `VarBitArray` instances
(`coVBA`, `sPrefVBA`, `offVBA`). -/
structure SlotPayloadCtx where
  /-- Four-Russians lookup table parameters (`AuxRegions 0, 2, 3`). -/
  frp : FRTablesParams
  /-- Slot-router and Zone-2 spillover context. -/
  rc : SlotRouterCtx
  /-- `VarBitArray` sub-chunk dimensions and `cubbiesPerFac`. -/
  dims : SlotVBADims
  /-- Primary `Layout` array offsets and bit-widths. -/
  arrs : SlotArrayOffsets
deriving Repr, DecidableEq

/-- Explicit 26-word left-associated register encoding of `SlotPayloadCtx`. -/
word_enc_structure slotPayloadCtxWords : SlotPayloadCtx where
  frp : frTablesParamsWords,
  rc : slotRouterCtxWords,
  dims : slotVBADimsWords,
  arrs : slotArrayOffsetsWords

instance : WordEncoding SlotPayloadCtx := ⟨26, slotPayloadCtxWords⟩

/-- `LevelTabsParams` (`AuxRegion 1`) projected from `pcx : SlotPayloadCtx`. -/
@[expose] def SlotPayloadCtx.ltp (pcx : SlotPayloadCtx) : LevelTabsParams :=
  ⟨pcx.frp, pcx.rc.offReg 1, pcx.rc.ell⟩

/-- Co-depth `VBAParams` (`instIdx = 0`, `AuxRegions 14..16`) projected from `pcx`. -/
@[expose] def SlotPayloadCtx.coVBA (pcx : SlotPayloadCtx) : VBAParams :=
  ⟨pcx.frp, pcx.dims.coDepthG, pcx.rc.ell, pcx.rc.numCubbies, pcx.rc.offReg 14,
    pcx.rc.regWords, pcx.arrs.offMeta, 0, pcx.dims.maxPages⟩

/-- Router `VBAParams` (`instIdx = 1`, `AuxRegions 20..22`) projected from `pcx`. -/
@[expose] def SlotPayloadCtx.sPrefVBA (pcx : SlotPayloadCtx) : VBAParams :=
  ⟨pcx.frp, pcx.dims.baseG, pcx.rc.ell, pcx.rc.numCubbies, pcx.rc.offReg 20,
    pcx.rc.regWords, pcx.arrs.offMeta, 1, pcx.dims.maxPages⟩

/-- Slot-offset `VBAParams` (`instIdx = 2`, `AuxRegions 17..19`) projected from `pcx`. -/
@[expose] def SlotPayloadCtx.offVBA (pcx : SlotPayloadCtx) : VBAParams :=
  ⟨pcx.frp, pcx.dims.baseG, pcx.rc.ell, pcx.rc.numCubbies, pcx.rc.offReg 17,
    pcx.rc.regWords, pcx.arrs.offMeta, 2, pcx.dims.maxPages⟩

/-- Word-size safety envelope for `pcx : SlotPayloadCtx` on a `w`-bit Word RAM. -/
structure SlotPayloadEnv (w : ℕ) (pcx : SlotPayloadCtx) : Prop where
  /-- Embedded slot-router envelope. -/
  rcEnv : SlotRouterEnv w pcx.rc
  /-- Embedded `LevelTabs` envelope. -/
  ltpEnv : LevelTabsEnv w pcx.ltp
  /-- Embedded co-depth `VarBitArray` envelope. -/
  coEnv : VBAEnv w pcx.coVBA
  /-- Embedded router `VarBitArray` envelope. -/
  sPrefEnv : VBAEnv w pcx.sPrefVBA
  /-- Embedded slot-offset `VarBitArray` envelope. -/
  offEnv : VBAEnv w pcx.offVBA
  /-- Shared base word address between `frp` and `rc`. -/
  frp_base_eq : pcx.frp.base = pcx.rc.base
  /-- Positive cubbies-per-facility stride. -/
  cPerFac_pos : 0 < pcx.dims.cPerFac
  /-- Quotient bit-width fits in a machine word. -/
  quotBits_le : pcx.arrs.quotBits ≤ w
  /-- Value bit-width fits in a machine word. -/
  valBits_le : pcx.arrs.valBits ≤ w

/-- Combined `SlotPayloadEnv`, Four-Russians table validity, and frontier allocation bounds for
read-only `SlotPayloadCtx` routines. -/
structure SlotPayloadPre (w : ℕ) (pcx : SlotPayloadCtx) (s : Memory.State) : Prop where
  /-- State-independent word-size safety envelope. -/
  env : SlotPayloadEnv w pcx
  /-- Four-Russians table validity against `s.frontier`. -/
  frpValid : pcx.frp.Valid s.frontier
  /-- All `32` auxiliary regions lie below `s.frontier`. -/
  haAux : pcx.rc.base + pcx.rc.offAux0 + 32 * pcx.rc.regWords ≤ s.frontier
  /-- Primary `Quotients` array lies below `s.frontier`. -/
  haQuot : pcx.rc.base + pcx.arrs.offQuot + packedWords pcx.rc.nMax pcx.arrs.quotBits w ≤
    s.frontier
  /-- Primary `Values` array lies below `s.frontier`. -/
  haVal : pcx.rc.base + pcx.arrs.offVal + packedWords pcx.rc.nMax pcx.arrs.valBits w ≤ s.frontier
  /-- Primary `Occupancy` bitmap array lies below `s.frontier`. -/
  haOcc : pcx.rc.base + pcx.arrs.offOcc + packedWords (4 * pcx.rc.nMax) 1 w ≤ s.frontier
  /-- Sliced `SlotMeta` region for all three `VarBitArray` instances lies below `s.frontier`. -/
  haMeta : pcx.rc.base + pcx.arrs.offMeta +
    ((3 * pcx.dims.maxPages) * vbaPageBits pcx.rc.ell) / w + 2 ≤ s.frontier

/-- Pure Zone-1 `sPref` reconstruction from intra-cubby slot `r`, optional bin size `optBinSz`
(`0` when `d = 0`, `P.binSize d` when `1 ≤ d ≤ P.depth`), and in-bin offset `off`. -/
@[expose] def reconstructZ1SPref (r optBinSz off : ℕ) : ℕ :=
  if optBinSz = 0 then off else (r / optBinSz) * optBinSz + off

/-- Exact recovery of `(P.preferredSlot hx).val` via `reconstructZ1SPref` from `P.InBin hx d r`
and the in-bin offset `(P.preferredSlot hx).val % P.binSize d`. -/
theorem reconstructZ1SPref_eq {P : BallsToSlots.KickTree.Params}
    (hx : Fin (2 ^ P.hashBits)) (d : Fin (P.depth + 1)) (r : Fin P.slotCount)
    (hin : P.InBin hx d r) :
    reconstructZ1SPref r.val (if d.val = 0 then 0 else P.binSize d)
      ((P.preferredSlot hx).val % P.binSize d) = (P.preferredSlot hx).val := by
  unfold reconstructZ1SPref
  by_cases hd0 : d.val = 0
  · simp only [hd0, ↓reduceIte]
    have hd : d = ⟨0, Nat.zero_lt_succ P.depth⟩ := Fin.ext hd0
    have hsz : P.binSize d = P.slotCount := by
      rw [hd, BallsToSlots.KickTree.Params.binSize, P.binExp_zero]
    rw [hsz]
    exact Nat.mod_eq_of_lt (P.preferredSlot hx).isLt
  · simp only [hd0, ↓reduceIte]
    have hbs_ne : P.binSize d ≠ 0 := (Nat.two_pow_pos _).ne'
    simp only [hbs_ne, ↓reduceIte]
    unfold BallsToSlots.KickTree.Params.InBin at hin
    rw [hin, Nat.mul_comm]
    exact Nat.div_add_mod _ _

/-- Pure physical-slot extraction returning `none` on empty/uninitialized slots and `some (ek, val)`
on occupied Zone-1 or Zone-2 slots. -/
@[expose] def slotRecordAt (pcx : SlotPayloadCtx) (k : ℕ) (mem : ℕ → ℕ)
    (coArr : ℕ → MiniArray ℕ pcx.dims.coDepthG)
    (offArr : ℕ → MiniArray ℕ pcx.dims.baseG) (slot : ℕ) : Option (EncodedKey × ℕ) :=
  if hslot : slot < pcx.rc.nMax ∧ 0 < pcx.dims.coDepthG ∧ 0 < pcx.dims.baseG ∧
      0 < pcx.dims.cPerFac then
    if readPacked (pcx.rc.base + pcx.arrs.offOcc) 1 pcx.rc.w mem slot = 0 then
      none
    else
      let quot := readPacked (pcx.rc.base + pcx.arrs.offQuot) pcx.arrs.quotBits pcx.rc.w mem slot
      let val := readPacked (pcx.rc.base + pcx.arrs.offVal) pcx.arrs.valBits pcx.rc.w mem slot
      let bWrap := bWrapAt pcx.rc mem slot
      let cubSz := 2 ^ (6 * pcx.rc.ell)
      if slot < pcx.rc.z1Slots then
        let fc := slot / cubSz
        let r := slot % cubSz
        let P := BallsToSlots.KickTree.standardParams (6 * pcx.rc.ell) (cubbyKickDepth k)
        let co := (coArr (slot / pcx.dims.coDepthG)).read
          ⟨slot % pcx.dims.coDepthG, Nat.mod_lt _ hslot.2.1⟩
        let off := (offArr (slot / pcx.dims.baseG)).read
          ⟨slot % pcx.dims.baseG, Nat.mod_lt _ hslot.2.2.1⟩
        if hd_le : co ≤ P.depth then
          let dLvl : Fin (P.depth + 1) := ⟨P.depth - co, by omega⟩
          let optBinSz := if dLvl.val = 0 then 0 else P.binSize dLvl
          let sPref := reconstructZ1SPref r optBinSz off &&& (cubSz - 1)
          some (⟨fc / pcx.dims.cPerFac, fc % pcx.dims.cPerFac, bWrap, sPref, quot⟩, val)
        else none
      else
        let z2Idx := slot - pcx.rc.z1Slots
        let fc := z2SlotFcAt pcx.rc mem z2Idx
        if fc < pcx.rc.numCubbies then
          let sPref := z2SlotSPrefAt pcx.rc mem z2Idx
          some (⟨fc / pcx.dims.cPerFac, fc % pcx.dims.cPerFac, bWrap, sPref, quot⟩, val)
        else none
  else none

/-! ### 2. `O(1)` physical-slot `EncodedKey` reader (`readSlotEKGenProg`) -/

/-- Word-encoded output `(found, val, ek)` of `readSlotEKGenProg`, where `found = 1` represents
`some (ek, val)` and `found = 0` represents `none`. -/
structure SlotReadOut where
  /-- Occupancy/validity flag (`1` = occupied and valid, `0` = empty/out-of-range). -/
  found : ℕ
  /-- Stored `valBits`-bit value word when `found = 1`. -/
  val : ℕ
  /-- Reconstructed `EncodedKey` when `found = 1`. -/
  ek : EncodedKey
deriving DecidableEq

/-- Explicit 7-word left-associated register encoding of `SlotReadOut`. -/
word_enc_structure slotReadOutWords : SlotReadOut where
  found : wordWords,
  val : wordWords,
  ek : encEncodedKey

instance : WordEncoding SlotReadOut := ⟨7, slotReadOutWords⟩

/-- Canonical conversion of `Option (EncodedKey × ℕ)` into `SlotReadOut`. -/
@[expose] def SlotReadOut.ofRecord : Option (EncodedKey × ℕ) → SlotReadOut
  | none => ⟨0, 0, ⟨0, 0, 0, 0, 0⟩⟩
  | some (ek, val) => ⟨1, val, ek⟩

private structure SlotSubInput where
  pcx : SlotPayloadCtx
  idx : ℕ
  quot : ℕ
  val : ℕ
  bWrap : ℕ

private word_enc_structure slotSubInputWords : SlotSubInput where
  pcx : slotPayloadCtxWords,
  idx : wordWords,
  quot : wordWords,
  val : wordWords,
  bWrap : wordWords

private theorem eight_mul_lt_two_pow {x : ℕ} (hx : 6 ≤ x) : 8 * x < 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h8 : 8 ≤ 2 ^ k := (by decide : 8 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos hk)
    rw [Nat.pow_succ]
    omega

private theorem haL_of_pre {w : ℕ} {pcx : SlotPayloadCtx} {s : Memory.State}
    (hpre : SlotPayloadPre w pcx s) (hpos : 0 < pcx.rc.numCubbies) :
    pcx.ltp.frp.base + pcx.ltp.offLvl +
      packedWords (pcx.ltp.ell + 2) pcx.ltp.ell w ≤ s.frontier := by
  have hrc := hpre.env.rcEnv
  have hEq := hrc.w_eq
  have hell := hrc.ell_ge
  have h16e := hrc.ell16_lt
  have h8 := eight_mul_lt_two_pow (by omega : 6 ≤ pcx.rc.ell)
  have hsq : (pcx.rc.ell + 2) * pcx.rc.ell ≤ 2 ^ (2 * pcx.rc.ell) := by
    have h1 : pcx.rc.ell + 2 ≤ 8 * pcx.rc.ell := by omega
    calc (pcx.rc.ell + 2) * pcx.rc.ell ≤ (8 * pcx.rc.ell) * (8 * pcx.rc.ell) :=
          Nat.mul_le_mul h1 (by omega)
      _ ≤ 2 ^ pcx.rc.ell * 2 ^ pcx.rc.ell := Nat.mul_le_mul h8.le h8.le
      _ = 2 ^ (2 * pcx.rc.ell) := by rw [← Nat.pow_add, Nat.two_mul]
  have hbits : (pcx.rc.ell + 2) * pcx.rc.ell ≤ pcx.rc.nMax := by
    calc (pcx.rc.ell + 2) * pcx.rc.ell ≤ 2 ^ (2 * pcx.rc.ell) := hsq
      _ ≤ 1 * 2 ^ (6 * pcx.rc.ell) := by
          rw [one_mul]
          exact Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ pcx.rc.z1Slots := Nat.mul_le_mul_right _ hpos
      _ ≤ pcx.rc.nMax := hrc.z1Slots_le
  have hpw : packedWords (pcx.rc.ell + 2) pcx.rc.ell w ≤ pcx.rc.regWords := by
    refine (?_ : _ ≤ packedWords pcx.rc.nMax 1 w).trans (hEq ▸ hrc.reg_nMax_1)
    unfold packedWords
    exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2
  have h2 : 2 * pcx.rc.regWords ≤ 32 * pcx.rc.regWords := Nat.mul_le_mul_right _ (by decide)
  dsimp only [SlotPayloadCtx.ltp, SlotRouterCtx.offReg]
  rw [hpre.env.frp_base_eq]
  linarith [hpre.haAux]

private theorem vbaPre_of_pre {w : ℕ} {pcx : SlotPayloadCtx} {s : Memory.State}
    (hpre : SlotPayloadPre w pcx s) (hpos : 0 < pcx.rc.numCubbies) :
    VBAPre w pcx.coVBA s ∧ VBAPre w pcx.offVBA s ∧
      LevelTabsPre w pcx.ltp s := by
  have hbase := hpre.env.frp_base_eq
  have haL := haL_of_pre hpre hpos
  have hhaA := hpre.haAux
  have hhaM := hpre.haMeta
  have hcoA : pcx.coVBA.frp.base + pcx.coVBA.offAux + 3 * pcx.coVBA.regWords ≤ s.frontier := by
    dsimp only [SlotPayloadCtx.coVBA, SlotRouterCtx.offReg]
    linarith
  have hoffA : pcx.offVBA.frp.base + pcx.offVBA.offAux + 3 * pcx.offVBA.regWords ≤ s.frontier := by
    dsimp only [SlotPayloadCtx.offVBA, SlotRouterCtx.offReg]
    linarith
  have hm0 : ((0 + 1) * pcx.dims.maxPages) * vbaPageBits pcx.rc.ell ≤
      (3 * pcx.dims.maxPages) * vbaPageBits pcx.rc.ell :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hcoM : pcx.coVBA.frp.base + pcx.coVBA.offMeta +
      (((pcx.coVBA.instIdx + 1) * pcx.coVBA.maxPages) * vbaPageBits pcx.coVBA.ell) /
        w + 2 ≤ s.frontier := by
    dsimp only [SlotPayloadCtx.coVBA]
    have hdiv := Nat.div_le_div_right (c := w) hm0
    omega
  have hoffM : pcx.offVBA.frp.base + pcx.offVBA.offMeta +
      (((pcx.offVBA.instIdx + 1) * pcx.offVBA.maxPages) * vbaPageBits pcx.offVBA.ell) /
        w + 2 ≤ s.frontier := by
    dsimp only [SlotPayloadCtx.offVBA]
    rw [show (2 + 1 : ℕ) = 3 by decide]
    omega
  exact ⟨⟨hpre.env.coEnv, hpre.frpValid, hcoA, hcoM⟩,
    ⟨hpre.env.offEnv, hpre.frpValid, hoffA, hoffM⟩,
    ⟨hpre.env.ltpEnv, hpre.frpValid, haL⟩⟩

private theorem slot_lt_vbaTotal {G numCubbies ell slot : ℕ} (hG : 0 < G)
    (hdvd : G ∣ 2 ^ (6 * ell)) (hslot : slot < numCubbies * 2 ^ (6 * ell)) :
    slot < numCubbies * (2 ^ (6 * ell) / G) * G := by
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, Nat.mul_div_cancel_left _ hG, Nat.mul_assoc, mul_comm m G, ← hm]
  exact hslot

private def readSlotZ1SubProg (d : SlotSubInput) : Memory.Prog SlotReadOut := do
  let pcx := d.pcx
  let rc := pcx.rc
  let dims := pcx.dims
  let z0 ← pure 0
  let c1 ← pure 1
  let emptyOut ← pure (SlotReadOut.mk z0 z0 (EncodedKey.mk z0 z0 z0 z0 z0))
  if 0 < dims.cPerFac then
    let e6 ← pure (6 * rc.ell)
    if e6 < rc.w then
      let cubSz ← pure (1 <<< e6)
      let maskCub ← pure (cubSz - 1)
      let z1 ← pure (rc.numCubbies * cubSz)
      if d.idx < z1 then
        let fc ← pure (d.idx >>> e6)
        let r ← pure (d.idx &&& maskCub)
        let fac ← pure (fc / dims.cPerFac)
        let cLoc ← pure (fc % dims.cPerFac)
        let off1 ← pure (rc.offAux0 + rc.regWords)
        let off14 ← pure (rc.offAux0 + 14 * rc.regWords)
        let off17 ← pure (rc.offAux0 + 17 * rc.regWords)
        let i2 ← pure 2
        let D ← readCubbyDepthGenProg (LevelTabsParams.mk pcx.frp off1 rc.ell)
        let co ← vbaReadGenProg (VBAParams.mk pcx.frp dims.coDepthG rc.ell rc.numCubbies
          off14 rc.regWords pcx.arrs.offMeta z0 dims.maxPages, d.idx)
        let off ← vbaReadGenProg (VBAParams.mk pcx.frp dims.baseG rc.ell rc.numCubbies
          off17 rc.regWords pcx.arrs.offMeta i2 dims.maxPages, d.idx)
        if co ≤ D then
          let dVal ← pure (D - co)
          let optBinSz ← readCubbyOptBinSizeGenProg
            (LevelTabsParams.mk pcx.frp off1 rc.ell, dVal)
          if optBinSz = 0 then
            let rawSP ← pure (off &&& maskCub)
            pure (SlotReadOut.mk c1 d.val ⟨fac, cLoc, d.bWrap, rawSP, d.quot⟩)
          else
            let q ← pure (r / optBinSz)
            let baseBin ← pure (q * optBinSz)
            let offM ← pure (off &&& maskCub)
            let rawSP ← pure ((baseBin + offM) &&& maskCub)
            pure (SlotReadOut.mk c1 d.val ⟨fac, cLoc, d.bWrap, rawSP, d.quot⟩)
        else pure emptyOut
      else pure emptyOut
    else pure emptyOut
  else pure emptyOut

private theorem slotPayloadPre_mono {w : ℕ} {pcx : SlotPayloadCtx} {s s' : Memory.State}
    (hs : s.frontier ≤ s'.frontier) (hpre : SlotPayloadPre w pcx s) :
    SlotPayloadPre w pcx s' :=
  ⟨hpre.env, hpre.frpValid.mono hs, hpre.haAux.trans hs, hpre.haQuot.trans hs,
    hpre.haVal.trans hs, hpre.haOcc.trans hs, hpre.haMeta.trans hs⟩

private theorem vbaPre_after_ltp {w : ℕ} {vp : VBAParams} {p : Memory.Prog ℕ} {s : Memory.State}
    (hpre : VBAPre w vp s) :
    VBAPre w vp ((Memory.spec 0).clientState s p) :=
  have hs := Memory.frontier_le_clientState (w := 0) s p
  ⟨hpre.1, hpre.2.1.mono hs, hpre.2.2.1.trans hs, hpre.2.2.2.trans hs⟩

private theorem clientResult_readPackedGen_fit {w base off k idx : ℕ} (hkw : k ≤ w)
    (s' : Memory.State) :
    Fits w ((Memory.spec 0).clientResult s'
      (readPackedGenProg (((base, off), (k, w)), idx))) := by
  dsimp only [readPackedGenProg]
  rw [clientResult_readPackedProg]
  exact (BitPackedArray.readPacked_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hkw)

private theorem SlotPayloadPre.haBWrap {w : ℕ} {pcx : SlotPayloadCtx} {s : Memory.State}
    (hpre : SlotPayloadPre w pcx s) :
    pcx.rc.base + (pcx.rc.offAux0 + 4 * pcx.rc.regWords) +
      packedWords pcx.rc.nMax 1 pcx.rc.w ≤ s.frontier := by
  have hr4 := hpre.env.rcEnv.w_eq ▸ hpre.env.rcEnv.reg_nMax_1
  have h5 : 5 * pcx.rc.regWords ≤ 32 * pcx.rc.regWords := Nat.mul_le_mul_right _ (by decide)
  linarith [hpre.haAux]

private theorem framedTriple_readPackedGen_rc {w w' : ℕ} (base offset N k idx : ℕ)
    {s : Memory.State} (hw_eq : w' = w) (hw : 0 < w) (hidx : idx < N)
    (hfr : base + offset + packedWords N k w' ≤ s.frontier) :
    Memory.FramedTriple w s (readPackedGenProg (((base, offset), (k, w')), idx)) 2 ∅
      fun r t => r = readPacked (base + offset) k w' s.mem idx ∧ t = s := by
  subst hw_eq
  exact framedTriple_readPackedGen hw hidx hfr

private theorem slotRouter_realize_bounds {w : ℕ} {rc : SlotRouterCtx} (hrc : SlotRouterEnv w rc) :
    (0 < rc.w) ∧ (65 ≤ rc.ell) ∧ (16 * rc.ell < rc.w) ∧ (2 < 2 ^ rc.w) ∧
      (1 <<< (6 * rc.ell) = 2 ^ (6 * rc.ell)) ∧ (2 ^ (6 * rc.ell) < 2 ^ rc.w) ∧
      (rc.z1Slots < 2 ^ rc.w) ∧ (rc.nMax < 2 ^ rc.w) ∧ (rc.w < 2 ^ rc.w) := by
  have hEq := hrc.w_eq
  have hw := hrc.w_pos
  have hell := hrc.ell_ge
  have h16e := hrc.ell16_lt
  have hcub := hrc.cubbiesSucc_lt
  have hn := hrc.nMax_lt.trans_le (Nat.pow_le_pow_right two_pos hrc.ptrB_le)
  subst hEq
  refine ⟨hw, hell, h16e,
    (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos (by omega)),
    (Nat.shiftLeft_eq 1 _).trans (one_mul _),
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt hcub,
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt hcub,
    hn, @Nat.lt_two_pow_self rc.w⟩

private theorem realizesBounded_readSlotZ1Sub :
    RealizesBounded .exact readSlotZ1SubProg slotSubInputWords slotReadOutWords
      (fun w d s => SlotPayloadPre w d.pcx s ∧ Fits w d.quot ∧ Fits w d.val ∧ Fits w d.bWrap)
      (fun _ _ => 0) := by
  unfold readSlotZ1SubProg
  realize [realizesBounded_readCubbyDepthGen, realizesBounded_vbaReadGen,
    realizesBounded_readCubbyOptBinSizeGen]
  all_goals
    obtain ⟨hpre, hfit_q, hfit_v, hfit_b⟩ := h
    have hEq := hpre.env.rcEnv.w_eq
    subst hEq
    obtain ⟨hw, hell, h16e, hw2, h1_6e, hcub_w, hz1_w, _, hw_pow⟩ :=
      slotRouter_realize_bounds hpre.env.rcEnv
    have hz1_prod : d.pcx.rc.numCubbies * 2 ^ (6 * d.pcx.rc.ell) < 2 ^ d.pcx.rc.w := hz1_w
    have haAux := hpre.haAux
    have hsf : s.frontier < 2 ^ d.pcx.rc.w := hmem.frontier_fits
    have h2_6e : 2 ^ (6 * d.pcx.rc.ell) + 2 ^ (6 * d.pcx.rc.ell) ≤ 2 ^ d.pcx.rc.w := by
      rw [show 2 ^ (6 * d.pcx.rc.ell) + 2 ^ (6 * d.pcx.rc.ell) =
        2 ^ (6 * d.pcx.rc.ell + 1) by rw [Nat.pow_succ, ← Nat.two_mul, Nat.mul_comm]]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hmask_lt (y : ℕ) : y &&& (2 ^ (6 * d.pcx.rc.ell) - 1) < 2 ^ (6 * d.pcx.rc.ell) := by
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
  all_goals first
    | exact (by simpa only [SlotPayloadCtx.ltp, SlotRouterCtx.offReg, Nat.one_mul] using
        hpre.env.ltpEnv)
    | exact vbaPre_after_ltp (by simpa only [SlotPayloadCtx.coVBA, SlotRouterCtx.offReg] using
        (vbaPre_of_pre hpre (Nat.pos_of_ne_zero fun h0 => by
          simp only [h0, zero_mul, Nat.not_lt_zero] at *)).1)
    | exact vbaPre_after_ltp (vbaPre_after_ltp (by
        simpa only [SlotPayloadCtx.offVBA, SlotRouterCtx.offReg] using
          (vbaPre_of_pre hpre (Nat.pos_of_ne_zero fun h0 => by
            simp only [h0, zero_mul, Nat.not_lt_zero] at *)).2.1))
    | (rw [h1_6e] at *
       first
         | exact hcub_w
         | exact Nat.one_le_two_pow
         | exact ((Nat.div_mul_le_self _ _).trans_lt (hmask_lt _)).trans hcub_w
         | exact (Nat.add_lt_add ((Nat.div_mul_le_self _ _).trans_lt (hmask_lt _))
             (hmask_lt _)).trans_le h2_6e
         | (try change _ < 2 ^ _
            omega))

private theorem readSlotZ1SubProg_framedTriple {w : ℕ} {pcx : SlotPayloadCtx} {k : ℕ}
    {s : Memory.State} (hpre : SlotPayloadPre w pcx s)
    (hfr_rep : FRTablesRep pcx.frp s.mem) (hlvl_rep : LevelTabsRep pcx.ltp k s.mem)
    {coArr : ℕ → MiniArray ℕ pcx.dims.coDepthG} {offArr : ℕ → MiniArray ℕ pcx.dims.baseG}
    (hco_rep : VarBitArrayRep pcx.coVBA coArr s.mem)
    (hoff_rep : VarBitArrayRep pcx.offVBA offArr s.mem)
    {slot : ℕ} (quot val bWrap : ℕ) (hz1 : slot < pcx.rc.z1Slots) :
    let cubSz := 2 ^ (6 * pcx.rc.ell)
    let P := BallsToSlots.KickTree.standardParams (6 * pcx.rc.ell) (cubbyKickDepth k)
    let hcG : 0 < pcx.dims.coDepthG := (by decide : 0 < 2).trans_le hpre.env.coEnv.G_ge
    let hbG : 0 < pcx.dims.baseG := (by decide : 0 < 2).trans_le hpre.env.offEnv.G_ge
    let co := (coArr (slot / pcx.dims.coDepthG)).read ⟨slot % pcx.dims.coDepthG, Nat.mod_lt _ hcG⟩
    let off := (offArr (slot / pcx.dims.baseG)).read ⟨slot % pcx.dims.baseG, Nat.mod_lt _ hbG⟩
    Memory.FramedTriple w s (readSlotZ1SubProg ⟨pcx, slot, quot, val, bWrap⟩) 24 ∅
      fun res t => t = s ∧ res = SlotReadOut.ofRecord (
        if hd_le : co ≤ P.depth then
          let dLvl : Fin (P.depth + 1) := ⟨P.depth - co, by omega⟩
          let optBinSz := if dLvl.val = 0 then 0 else P.binSize dLvl
          let sPref := reconstructZ1SPref (slot % cubSz) optBinSz off &&& (cubSz - 1)
          some (⟨slot / cubSz / pcx.dims.cPerFac, slot / cubSz % pcx.dims.cPerFac,
            bWrap, sPref, quot⟩, val)
        else none) := by
  have hrc := hpre.env.rcEnv
  have hEq := hrc.w_eq
  have hpos_nc : 0 < pcx.rc.numCubbies := Nat.pos_of_ne_zero fun h0 => by
    simp only [SlotRouterCtx.z1Slots, h0, zero_mul, Nat.not_lt_zero] at hz1
  obtain ⟨hcoPre, hoffPre, hltpPre⟩ := vbaPre_of_pre hpre hpos_nc
  have hcG : 0 < pcx.dims.coDepthG := (by decide : 0 < 2).trans_le hpre.env.coEnv.G_ge
  have hbG : 0 < pcx.dims.baseG := (by decide : 0 < 2).trans_le hpre.env.offEnv.G_ge
  have h1_6e : 1 <<< (6 * pcx.rc.ell) = 2 ^ (6 * pcx.rc.ell) :=
    (Nat.shiftLeft_eq 1 _).trans (one_mul _)
  have hz1_prog : pcx.rc.numCubbies * (1 <<< (6 * pcx.rc.ell)) = pcx.rc.z1Slots :=
    congrArg (pcx.rc.numCubbies * ·) h1_6e
  have h16e := hrc.ell16_lt
  have hw_lt : 6 * pcx.rc.ell < pcx.rc.w := hEq ▸ (by omega)
  dsimp only [SlotPayloadCtx.ltp, SlotPayloadCtx.coVBA, SlotPayloadCtx.offVBA,
    SlotRouterCtx.offReg] at hltpPre hcoPre hoffPre hlvl_rep hco_rep hoff_rep
  rw [Nat.one_mul] at hltpPre hlvl_rep
  unfold readSlotZ1SubProg
  dsimp only
  simp only [hpre.env.cPerFac_pos, hw_lt, hz1_prog, hz1, pure_bind, ↓reduceIte]
  refine Memory.FramedTriple.call_eq
    ((framedTriple_readCubbyDepthGen hltpPre.1 hlvl_rep hltpPre.2.2).mono le_rfl
      fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _) (c₂ := 22) ?_
  refine Memory.FramedTriple.call_eq
    ((framedTriple_vbaReadGen hcoPre hfr_rep hco_rep
      (slot_lt_vbaTotal hcG hpre.env.coEnv.G_dvd hz1)).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
    (Set.empty_subset _) (c₂ := 12) ?_
  refine Memory.FramedTriple.call_eq
    ((framedTriple_vbaReadGen hoffPre hfr_rep hoff_rep
      (slot_lt_vbaTotal hbG hpre.env.offEnv.G_dvd hz1)).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
    (Set.empty_subset _) (c₂ := 2) ?_
  set P := BallsToSlots.KickTree.standardParams (6 * pcx.rc.ell) (cubbyKickDepth k)
  set co := (coArr (slot / pcx.dims.coDepthG)).read ⟨slot % pcx.dims.coDepthG, Nat.mod_lt _ hcG⟩
  by_cases hco : co ≤ P.depth
  · rw [ite_eq_left hco, dite_eq_left hco]
    dsimp only [SlotReadOut.ofRecord]
    let dFin : Fin (P.depth + 1) := ⟨P.depth - co, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    refine Memory.FramedTriple.call_eq
      ((framedTriple_readCubbyOptBinSizeGen hltpPre.1 hlvl_rep hltpPre.2.2 dFin).mono le_rfl
        fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _) (c₂ := 0) ?_
    have hsh : slot >>> (6 * pcx.rc.ell) = slot / 2 ^ (6 * pcx.rc.ell) :=
      Nat.shiftRight_eq_div_pow _ _
    framed_triple
    · rename_i hopt0
      dsimp only [dFin, P, co] at hopt0
      unfold reconstructZ1SPref
      simp only [hopt0, ↓reduceIte, h1_6e, hsh, and_self]
    · rename_i hopt_ne
      dsimp only [dFin, P, co] at hopt_ne
      unfold reconstructZ1SPref
      simp only [ite_eq_right hopt_ne, h1_6e, hsh]
      refine ⟨trivial, ?_⟩
      congr 2
      dsimp only [dFin, P, co]
      simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod_mod]
  · rw [ite_eq_right hco, dite_eq_right hco]
    dsimp only [SlotReadOut.ofRecord]
    framed_triple

attribute [irreducible] readSlotZ1SubProg

private def readSlotZ2SubProg (d : SlotSubInput) : Memory.Prog SlotReadOut := do
  let pcx := d.pcx
  let rc := pcx.rc
  let dims := pcx.dims
  let z0 ← pure 0
  let c1 ← pure 1
  let emptyOut ← pure (SlotReadOut.mk z0 z0 (EncodedKey.mk z0 z0 z0 z0 z0))
  if 0 < dims.cPerFac then
    let e6 ← pure (6 * rc.ell)
    if e6 < rc.w then
      let cubSz ← pure (1 <<< e6)
      let z1 ← pure (rc.numCubbies * cubSz)
      if z1 ≤ rc.nMax then
        let cap ← pure (rc.nMax - z1)
        if d.idx < cap then do
          let off7 ← pure (rc.offAux0 + 7 * rc.regWords)
          let off23 ← pure (rc.offAux0 + 23 * rc.regWords)
          let fc ← readPackedGenProg (((rc.base, off7), (rc.ptrB, rc.w)), d.idx)
          if fc < rc.numCubbies then do
            let sPref ← readPackedGenProg (((rc.base, off23), (e6, rc.w)), d.idx)
            let fac ← pure (fc / dims.cPerFac)
            let cLoc ← pure (fc % dims.cPerFac)
            pure (SlotReadOut.mk c1 d.val ⟨fac, cLoc, d.bWrap, sPref, d.quot⟩)
          else pure emptyOut
        else pure emptyOut
      else pure emptyOut
    else pure emptyOut
  else pure emptyOut

private theorem realizesBounded_readSlotZ2Sub :
    RealizesBounded .exact readSlotZ2SubProg slotSubInputWords slotReadOutWords
      (fun w d s => SlotPayloadPre w d.pcx s ∧ Fits w d.quot ∧ Fits w d.val ∧ Fits w d.bWrap)
      (fun _ _ => 0) := by
  unfold readSlotZ2SubProg
  realize [realizesBounded_readPackedGen]
  all_goals
    obtain ⟨hpre, hfit_q, hfit_v, hfit_b⟩ := h
    have hrc := hpre.env.rcEnv
    have hEq := hrc.w_eq
    have h1_6e : 1 <<< (6 * d.pcx.rc.ell) = 2 ^ (6 * d.pcx.rc.ell) :=
      (Nat.shiftLeft_eq 1 _).trans (one_mul _)
    have hz1_eq : d.pcx.rc.numCubbies * (1 <<< (6 * d.pcx.rc.ell)) = d.pcx.rc.z1Slots := by
      rw [h1_6e]
      rfl
    have hcap_eq : d.pcx.rc.nMax - d.pcx.rc.z1Slots = d.pcx.rc.z2Cap := rfl
    simp only [hz1_eq, hcap_eq] at *
    subst hEq
    obtain ⟨hw, hell, h16e, hw2, _, hcub_w, hz1_w, hn_w, hw_pow⟩ :=
      slotRouter_realize_bounds hrc
    have hpBw := hrc.ptrB_le
    have hsf : s.frontier < 2 ^ d.pcx.rc.w := hmem.frontier_fits
    have hz2_w : d.pcx.rc.z2Cap < 2 ^ d.pcx.rc.w := by
      unfold SlotRouterCtx.z2Cap
      omega
    have hnc_w : d.pcx.rc.numCubbies < 2 ^ d.pcx.rc.w :=
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans_lt hz1_w
    have h7 : d.pcx.rc.base + (d.pcx.rc.offAux0 + 7 * d.pcx.rc.regWords) +
        packedWords d.pcx.rc.z2Cap d.pcx.rc.ptrB d.pcx.rc.w ≤ s.frontier := by
      have hr7 := hrc.reg_z2Cap_ptrB
      have h8 : 8 * d.pcx.rc.regWords ≤ 32 * d.pcx.rc.regWords := Nat.mul_le_mul_right _ (by decide)
      linarith [hpre.haAux]
    have h23 : d.pcx.rc.base + (d.pcx.rc.offAux0 + 23 * d.pcx.rc.regWords) +
        packedWords d.pcx.rc.z2Cap (6 * d.pcx.rc.ell) d.pcx.rc.w ≤ s.frontier := by
      have hr23 := hrc.reg_z2Cap_6e
      have h24 : 24 * d.pcx.rc.regWords ≤ 32 * d.pcx.rc.regWords :=
        Nat.mul_le_mul_right _ (by decide)
      linarith [hpre.haAux]
    have hfr7 : Fits d.pcx.rc.w (d.pcx.rc.base + (d.pcx.rc.offAux0 + 7 * d.pcx.rc.regWords) +
        packedWords d.pcx.rc.z2Cap d.pcx.rc.ptrB d.pcx.rc.w) := hmem.frontier_fits.of_le h7
    have hfr23 : Fits d.pcx.rc.w (d.pcx.rc.base + (d.pcx.rc.offAux0 + 23 * d.pcx.rc.regWords) +
        packedWords d.pcx.rc.z2Cap (6 * d.pcx.rc.ell) d.pcx.rc.w) := hmem.frontier_fits.of_le h23
  all_goals first
    | (refine ⟨d.pcx.rc.z2Cap, rfl, hw, hpBw, by omega, ?_⟩
       exact hfr7)
    | (refine ⟨d.pcx.rc.z2Cap, rfl, hw, by omega, by omega, ?_⟩
       exact hfr23)
    | (try change _ < 2 ^ _
       omega)

private theorem readSlotZ2SubProg_framedTriple {w : ℕ} {pcx : SlotPayloadCtx}
    {s : Memory.State} (hpre : SlotPayloadPre w pcx s) {z2Idx : ℕ} (quot val bWrap : ℕ)
    (hz2 : z2Idx < pcx.rc.z2Cap) :
    Memory.FramedTriple w s (readSlotZ2SubProg ⟨pcx, z2Idx, quot, val, bWrap⟩) 4 ∅
      fun res t => t = s ∧ res = SlotReadOut.ofRecord (
        let fc := z2SlotFcAt pcx.rc s.mem z2Idx
        if fc < pcx.rc.numCubbies then
          let sPref := z2SlotSPrefAt pcx.rc s.mem z2Idx
          some (⟨fc / pcx.dims.cPerFac, fc % pcx.dims.cPerFac, bWrap, sPref, quot⟩, val)
        else none) := by
  have hrc := hpre.env.rcEnv
  have hEq := hrc.w_eq
  have hw := hrc.w_pos
  have h16e := hrc.ell16_lt
  have h1_6e : 1 <<< (6 * pcx.rc.ell) = 2 ^ (6 * pcx.rc.ell) := by rw [Nat.shiftLeft_eq, one_mul]
  have hz1_prog : pcx.rc.numCubbies * (1 <<< (6 * pcx.rc.ell)) = pcx.rc.z1Slots := by
    rw [h1_6e]
    rfl
  have hcap_prog : pcx.rc.nMax - pcx.rc.z1Slots = pcx.rc.z2Cap := rfl
  have ha7 : pcx.rc.base + (pcx.rc.offAux0 + 7 * pcx.rc.regWords) +
      packedWords pcx.rc.z2Cap pcx.rc.ptrB pcx.rc.w ≤ s.frontier := by
    have hr7 := hEq ▸ hrc.reg_z2Cap_ptrB
    have h8 : 8 * pcx.rc.regWords ≤ 32 * pcx.rc.regWords := Nat.mul_le_mul_right _ (by decide)
    linarith [hpre.haAux]
  have ha23 : pcx.rc.base + (pcx.rc.offAux0 + 23 * pcx.rc.regWords) +
      packedWords pcx.rc.z2Cap (6 * pcx.rc.ell) pcx.rc.w ≤ s.frontier := by
    have hr23 := hEq ▸ hrc.reg_z2Cap_6e
    have h24 : 24 * pcx.rc.regWords ≤ 32 * pcx.rc.regWords := Nat.mul_le_mul_right _ (by decide)
    linarith [hpre.haAux]
  have hft7 := framedTriple_readPackedGen_rc pcx.rc.base (pcx.rc.offAux0 + 7 * pcx.rc.regWords)
    pcx.rc.z2Cap pcx.rc.ptrB z2Idx hEq hw hz2 ha7
  have hft23 := framedTriple_readPackedGen_rc pcx.rc.base (pcx.rc.offAux0 + 23 * pcx.rc.regWords)
    pcx.rc.z2Cap (6 * pcx.rc.ell) z2Idx hEq hw hz2 ha23
  have hw_lt : 6 * pcx.rc.ell < pcx.rc.w := hEq ▸ (by omega)
  unfold readSlotZ2SubProg
  dsimp only
  simp only [hpre.env.cPerFac_pos, hw_lt, hz1_prog, hrc.z1Slots_le, hcap_prog, hz2, pure_bind,
    ↓reduceIte]
  refine Memory.FramedTriple.call_eq hft7 (Set.empty_subset _) (c₂ := 2) ?_
  by_cases hfc : z2SlotFcAt pcx.rc s.mem z2Idx < pcx.rc.numCubbies
  · simp only [show readPacked (pcx.rc.base + (pcx.rc.offAux0 + 7 * pcx.rc.regWords))
      pcx.rc.ptrB pcx.rc.w s.mem z2Idx = z2SlotFcAt pcx.rc s.mem z2Idx from rfl,
      hfc, ↓reduceIte, SlotReadOut.ofRecord]
    refine Memory.FramedTriple.call_eq hft23 (Set.empty_subset _) (c₂ := 0) ?_
    framed_triple
  · simp only [show readPacked (pcx.rc.base + (pcx.rc.offAux0 + 7 * pcx.rc.regWords))
      pcx.rc.ptrB pcx.rc.w s.mem z2Idx = z2SlotFcAt pcx.rc s.mem z2Idx from rfl,
      hfc, ↓reduceIte, SlotReadOut.ofRecord]
    framed_triple

attribute [irreducible] readSlotZ2SubProg

/-- Non-exposed `O(1)` Word-RAM subroutine reading `SlotReadOut` from physical slot `d.2` of
`d.1 : SlotPayloadCtx` (`cost ≤ 32`). -/
def readSlotEKGenProg : SlotPayloadCtx × ℕ → Memory.Prog SlotReadOut
  | (pcx, slot) => do
    let rc := pcx.rc
    let arrs := pcx.arrs
    let dims := pcx.dims
    let z0 ← pure 0
    let c1 ← pure 1
    let emptyOut ← pure (SlotReadOut.mk z0 z0 (EncodedKey.mk z0 z0 z0 z0 z0))
    if slot < rc.nMax then
      if 0 < dims.cPerFac then
        let e6 ← pure (6 * rc.ell)
        if e6 < rc.w then
          let cubSz ← pure (1 <<< e6)
          let z1 ← pure (rc.numCubbies * cubSz)
          if z1 ≤ rc.nMax then
            let occ ← readPackedGenProg (((rc.base, arrs.offOcc), (c1, rc.w)), slot)
            if occ = 0 then
              pure emptyOut
            else do
              let quot ← readPackedGenProg (((rc.base, arrs.offQuot), (arrs.quotBits, rc.w)), slot)
              let val ← readPackedGenProg (((rc.base, arrs.offVal), (arrs.valBits, rc.w)), slot)
              let off4 ← pure (rc.offAux0 + 4 * rc.regWords)
              let bWrap ← readPackedGenProg (((rc.base, off4), (c1, rc.w)), slot)
              if slot < z1 then
                readSlotZ1SubProg ⟨pcx, slot, quot, val, bWrap⟩
              else
                let z2Idx ← pure (slot - z1)
                readSlotZ2SubProg ⟨pcx, z2Idx, quot, val, bWrap⟩
          else pure emptyOut
        else pure emptyOut
      else pure emptyOut
    else pure emptyOut

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate
for `readSlotEKGenProg`. -/
theorem realizesBounded_readSlotEKGen :
    RealizesBounded .exact readSlotEKGenProg
      (WordEncoding.encode (α := SlotPayloadCtx × ℕ)) (WordEncoding.encode (α := SlotReadOut))
      (fun w d s => SlotPayloadPre w d.1 s) (fun _ _ => 0) := by
  unfold readSlotEKGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_readSlotZ1Sub,
    realizesBounded_readSlotZ2Sub]
  all_goals
    rcases d with ⟨pcx, slot⟩
    have hrc := h.env.rcEnv
    have hEq := hrc.w_eq
    have hz1_eq : pcx.rc.numCubbies * (1 <<< (6 * pcx.rc.ell)) = pcx.rc.z1Slots :=
      congrArg (pcx.rc.numCubbies * ·) ((Nat.shiftLeft_eq 1 _).trans (one_mul _))
    simp only [hz1_eq] at *
    subst hEq
    obtain ⟨hw, hell, h16e, hw2, _, hcub_w, hz1_w, hn_w, hw_pow⟩ :=
      slotRouter_realize_bounds hrc
    have hqB_w := h.env.quotBits_le
    have hvB_w := h.env.valBits_le
    have hsf : s.frontier < 2 ^ pcx.rc.w := hmem.frontier_fits
    have h4 := h.haBWrap
    let s1 := (Memory.spec 0).clientState s
      (readPackedGenProg (((pcx.rc.base, pcx.arrs.offOcc), (1, pcx.rc.w)), slot))
    let s2 := (Memory.spec 0).clientState s1
      (readPackedGenProg (((pcx.rc.base, pcx.arrs.offQuot), (pcx.arrs.quotBits, pcx.rc.w)),
        slot))
    let s3 := (Memory.spec 0).clientState s2
      (readPackedGenProg (((pcx.rc.base, pcx.arrs.offVal), (pcx.arrs.valBits, pcx.rc.w)), slot))
  all_goals first
    | (refine ⟨4 * pcx.rc.nMax, rfl, hw, Nat.succ_le_of_lt hw, by omega, ?_⟩
       exact hmem.frontier_fits.of_le h.haOcc)
    | (refine ⟨pcx.rc.nMax, rfl, hw, hqB_w, by omega, ?_⟩
       exact hmem.frontier_fits.of_le h.haQuot)
    | (refine ⟨pcx.rc.nMax, rfl, hw, hvB_w, by omega, ?_⟩
       exact hmem.frontier_fits.of_le h.haVal)
    | (refine ⟨pcx.rc.nMax, rfl, hw, Nat.succ_le_of_lt hw, by omega, ?_⟩
       exact hmem.frontier_fits.of_le h4)
    | refine slotPayloadPre_mono ?_ h
    | (try change _ < 2 ^ _
       omega)
    | exact @clientResult_readPackedGen_fit pcx.rc.w pcx.rc.base pcx.arrs.offQuot
        pcx.arrs.quotBits slot hqB_w s1
    | exact @clientResult_readPackedGen_fit pcx.rc.w pcx.rc.base pcx.arrs.offVal
        pcx.arrs.valBits slot hvB_w s2
    | exact @clientResult_readPackedGen_fit pcx.rc.w pcx.rc.base
        (pcx.rc.offAux0 + 4 * pcx.rc.regWords) 1 slot (Nat.succ_le_of_lt hw) s3
  all_goals
    iterate 4 refine le_trans ?_ (Memory.frontier_le_clientState (w := 0) _ _)
    exact le_rfl

private theorem readSlotEKGenProg_ft_empty {w : ℕ} {pcx : SlotPayloadCtx} {s : Memory.State}
    (hpre : SlotPayloadPre w pcx s) {slot : ℕ} (hslot : slot < pcx.rc.nMax)
    (hocc0 : readPacked (pcx.rc.base + pcx.arrs.offOcc) 1 pcx.rc.w s.mem slot = 0) :
    Memory.FramedTriple w s (readSlotEKGenProg (pcx, slot)) 32 ∅ fun res t =>
      t = s ∧ res = ⟨0, 0, ⟨0, 0, 0, 0, 0⟩⟩ ∧ res.val < 2 ^ pcx.arrs.valBits := by
  have hrc := hpre.env.rcEnv
  have hEq := hrc.w_eq
  have hw := hrc.w_pos
  have h16e := hrc.ell16_lt
  have hz1_prog : pcx.rc.numCubbies * (1 <<< (6 * pcx.rc.ell)) = pcx.rc.z1Slots :=
    congrArg (pcx.rc.numCubbies * ·) ((Nat.shiftLeft_eq 1 _).trans (one_mul _))
  have hftO := framedTriple_readPackedGen_rc pcx.rc.base pcx.arrs.offOcc (4 * pcx.rc.nMax) 1 slot
    hEq hw (by omega) (hEq ▸ hpre.haOcc)
  have hw_lt : 6 * pcx.rc.ell < pcx.rc.w := hEq ▸ (by omega)
  unfold readSlotEKGenProg
  dsimp only
  simp only [hslot, hpre.env.cPerFac_pos, hw_lt, hz1_prog, hrc.z1Slots_le, pure_bind, ↓reduceIte]
  refine Memory.FramedTriple.call_eq hftO (Set.empty_subset _) (c₂ := 30) ?_
  rw [ite_eq_left hocc0]
  framed_triple
  exact ⟨rfl, rfl, Nat.two_pow_pos _⟩

private theorem slotReadOut_val_lt_dite {P : Prop} [Decidable P] {ek : P → EncodedKey}
    {v M : ℕ} (hv : v < M) :
    (SlotReadOut.ofRecord (if h : P then some (ek h, v) else none)).val < M := by
  by_cases h : P
  · simp only [h, ↓reduceDIte, SlotReadOut.ofRecord]
    exact hv
  · simp only [h, ↓reduceDIte, SlotReadOut.ofRecord]
    exact Nat.zero_lt_of_lt hv

private theorem slotReadOut_val_lt_ite {P : Prop} [Decidable P] {ek : EncodedKey} {v M : ℕ}
    (hv : v < M) :
    (SlotReadOut.ofRecord (if P then some (ek, v) else none)).val < M := by
  by_cases h : P
  · simp only [h, ↓reduceIte, SlotReadOut.ofRecord]
    exact hv
  · simp only [h, ↓reduceIte, SlotReadOut.ofRecord]
    exact Nat.zero_lt_of_lt hv

/-- **Read-only `Memory.FramedTriple` specification of `readSlotEKGenProg`**: preserves `s`,
issues empty-frame read-only steps (`cost ≤ 32`), and returns
`SlotReadOut.ofRecord (slotRecordAt pcx k s.mem coArr offArr slot)` with
`res.val < 2 ^ pcx.arrs.valBits`. -/
theorem readSlotEKGenProg_framedTriple {w : ℕ} {pcx : SlotPayloadCtx} {k : ℕ}
    {s : Memory.State} (hpre : SlotPayloadPre w pcx s)
    (hfr_rep : FRTablesRep pcx.frp s.mem) (hlvl_rep : LevelTabsRep pcx.ltp k s.mem)
    {coArr : ℕ → MiniArray ℕ pcx.dims.coDepthG} {offArr : ℕ → MiniArray ℕ pcx.dims.baseG}
    (hco_rep : VarBitArrayRep pcx.coVBA coArr s.mem)
    (hoff_rep : VarBitArrayRep pcx.offVBA offArr s.mem)
    {slot : ℕ} (hslot : slot < pcx.rc.nMax) :
    Memory.FramedTriple w s (readSlotEKGenProg (pcx, slot)) 32 ∅ fun res t =>
      t = s ∧ res = SlotReadOut.ofRecord (slotRecordAt pcx k s.mem coArr offArr slot) ∧
      res.val < 2 ^ pcx.arrs.valBits := by
  have hcG := (by decide : 0 < 2).trans_le hpre.env.coEnv.G_ge
  have hbG := (by decide : 0 < 2).trans_le hpre.env.offEnv.G_ge
  by_cases hocc0 : readPacked (pcx.rc.base + pcx.arrs.offOcc) 1 pcx.rc.w s.mem slot = 0
  · refine (readSlotEKGenProg_ft_empty hpre hslot hocc0).mono le_rfl fun _ _ ⟨ht, hres, hv⟩ => ?_
    unfold slotRecordAt
    rw [dite_eq_left ⟨hslot, hcG, hbG, hpre.env.cPerFac_pos⟩, ite_eq_left hocc0]
    exact ⟨ht, hres, hv⟩
  have hrc := hpre.env.rcEnv
  have hEq := hrc.w_eq
  have hw := hrc.w_pos
  have hz1_prog : pcx.rc.numCubbies * (1 <<< (6 * pcx.rc.ell)) = pcx.rc.z1Slots :=
    congrArg (pcx.rc.numCubbies * ·) ((Nat.shiftLeft_eq 1 _).trans (one_mul _))
  set quot := readPacked (pcx.rc.base + pcx.arrs.offQuot) pcx.arrs.quotBits pcx.rc.w s.mem slot
  set val := readPacked (pcx.rc.base + pcx.arrs.offVal) pcx.arrs.valBits pcx.rc.w s.mem slot
  set bWrap := readPacked (pcx.rc.base + (pcx.rc.offAux0 + 4 * pcx.rc.regWords))
    1 pcx.rc.w s.mem slot
  have hv_lt : val < 2 ^ pcx.arrs.valBits := BitPackedArray.readPacked_lt _ _ _ _ _
  have h16e := hrc.ell16_lt
  have hw_lt : 6 * pcx.rc.ell < pcx.rc.w := by omega
  unfold readSlotEKGenProg
  dsimp only
  simp only [hslot, hpre.env.cPerFac_pos, hw_lt, hz1_prog, hrc.z1Slots_le, pure_bind, ↓reduceIte]
  refine Memory.FramedTriple.call_eq (framedTriple_readPackedGen_rc pcx.rc.base pcx.arrs.offOcc
    (4 * pcx.rc.nMax) 1 slot hEq hw (by omega) (hEq ▸ hpre.haOcc)) (Set.empty_subset _)
    (c₂ := 30) ?_
  rw [ite_eq_right hocc0]
  refine Memory.FramedTriple.call_eq (framedTriple_readPackedGen_rc pcx.rc.base pcx.arrs.offQuot
    pcx.rc.nMax pcx.arrs.quotBits slot hEq hw hslot (hEq ▸ hpre.haQuot)) (Set.empty_subset _)
    (c₂ := 28) ?_
  refine Memory.FramedTriple.call_eq (framedTriple_readPackedGen_rc pcx.rc.base pcx.arrs.offVal
    pcx.rc.nMax pcx.arrs.valBits slot hEq hw hslot (hEq ▸ hpre.haVal)) (Set.empty_subset _)
    (c₂ := 26) ?_
  refine Memory.FramedTriple.call_eq (framedTriple_readPackedGen_rc pcx.rc.base
    (pcx.rc.offAux0 + 4 * pcx.rc.regWords) pcx.rc.nMax 1 slot hEq hw hslot (hEq ▸ hpre.haBWrap))
    (Set.empty_subset _) (c₂ := 24) ?_
  by_cases hz1 : slot < pcx.rc.z1Slots
  · rw [ite_eq_left hz1]
    refine (readSlotZ1SubProg_framedTriple hpre hfr_rep hlvl_rep hco_rep hoff_rep quot val bWrap
      hz1).mono le_rfl fun _ _ ⟨ht, hres⟩ => ?_
    unfold slotRecordAt
    rw [dite_eq_left ⟨hslot, hcG, hbG, hpre.env.cPerFac_pos⟩, ite_eq_right hocc0, ite_eq_left hz1]
    dsimp only [bWrapAt, SlotRouterCtx.offReg, bWrap] at hres ⊢
    exact ⟨ht, hres, hres ▸ slotReadOut_val_lt_dite hv_lt⟩
  · rw [ite_eq_right hz1]
    have hz2 : slot - pcx.rc.z1Slots < pcx.rc.z2Cap := by
      unfold SlotRouterCtx.z2Cap
      omega
    refine (readSlotZ2SubProg_framedTriple hpre quot val bWrap hz2).mono (by decide)
      fun _ _ ⟨ht, hres⟩ => ?_
    unfold slotRecordAt
    rw [dite_eq_left ⟨hslot, hcG, hbG, hpre.env.cPerFac_pos⟩, ite_eq_right hocc0, ite_eq_right hz1]
    dsimp only [bWrapAt, SlotRouterCtx.offReg, bWrap] at hres ⊢
    exact ⟨ht, hres, hres ▸ slotReadOut_val_lt_ite hv_lt⟩

attribute [irreducible] readSlotEKGenProg

/-! ### 3. Key-match verification (`checkSlotMatchGenProg`) -/

/-- Input record `(pcx, slot, target)` for `checkSlotMatchGenProg`. -/
structure SlotMatchInput where
  /-- Slot-payload runtime context. -/
  pcx : SlotPayloadCtx
  /-- Physical slot index `slot < pcx.rc.nMax`. -/
  slot : ℕ
  /-- Target `EncodedKey` computed from the queried key. -/
  target : EncodedKey
deriving DecidableEq

/-- Explicit 32-word left-associated register encoding of `SlotMatchInput`. -/
word_enc_structure slotMatchInputWords : SlotMatchInput where
  pcx : slotPayloadCtxWords,
  slot : wordWords,
  target : encEncodedKey

instance : WordEncoding SlotMatchInput := ⟨32, slotMatchInputWords⟩

/-- Non-exposed `O(1)` Word-RAM subroutine checking whether physical slot `d.slot` is occupied by
`d.target` without calling `decodeKeyGenProg`, returning `some val` on match (`cost ≤ 32`). -/
def checkSlotMatchGenProg (d : SlotMatchInput) : Memory.Prog (Option ℕ) := do
  let res ← readSlotEKGenProg (d.pcx, d.slot)
  if res.found = 0 then
    pure none
  else
    if res.ek.fac = d.target.fac then
      if res.ek.cLocal = d.target.cLocal then
        if res.ek.bWrap = d.target.bWrap then
          if res.ek.sPref = d.target.sPref then
            if res.ek.quot = d.target.quot then
              pure (some res.val)
            else pure none
          else pure none
        else pure none
      else pure none
    else pure none

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate
for `checkSlotMatchGenProg`. -/
theorem realizesBounded_checkSlotMatchGen :
    RealizesBounded .exact checkSlotMatchGenProg slotMatchInputWords
      (WordEncoding.encode (α := Option ℕ))
      (fun w d s => SlotPayloadPre w d.pcx s) (fun _ _ => 0) := by
  unfold checkSlotMatchGenProg
  realize [realizesBounded_readSlotEKGen]
  all_goals
    have hw := h.env.rcEnv.w_pos
    have hw_pow : Fits w 1 := Nat.one_lt_two_pow hw.ne'
  all_goals first
    | exact h
    | exact hw_pow

/-- **Read-only `Memory.FramedTriple` specification of `checkSlotMatchGenProg`**: preserves `s`,
issues empty-frame read-only steps (`cost ≤ 32`), and returns `some val` iff
`slotRecordAt d.pcx k s.mem coArr offArr d.slot = some (d.target, val)`. -/
theorem checkSlotMatchGenProg_framedTriple {w : ℕ} {d : SlotMatchInput} {k : ℕ}
    {s : Memory.State} (hpre : SlotPayloadPre w d.pcx s)
    (hfr_rep : FRTablesRep d.pcx.frp s.mem) (hlvl_rep : LevelTabsRep d.pcx.ltp k s.mem)
    {coArr : ℕ → MiniArray ℕ d.pcx.dims.coDepthG}
    {offArr : ℕ → MiniArray ℕ d.pcx.dims.baseG}
    (hco_rep : VarBitArrayRep d.pcx.coVBA coArr s.mem)
    (hoff_rep : VarBitArrayRep d.pcx.offVBA offArr s.mem)
    (hslot : d.slot < d.pcx.rc.nMax) :
    Memory.FramedTriple w s (checkSlotMatchGenProg d) 32 ∅ fun res t =>
      t = s ∧ res = match slotRecordAt d.pcx k s.mem coArr offArr d.slot with
        | none => none
        | some (ek, val) => if ek = d.target then some val else none := by
  have hft := readSlotEKGenProg_framedTriple hpre hfr_rep hlvl_rep hco_rep hoff_rep hslot
  unfold checkSlotMatchGenProg
  refine Memory.FramedTriple.call_eq (hft.mono le_rfl fun _ _ h => ⟨h.2.1, h.1⟩)
    (Set.empty_subset _) (c₂ := 0) ?_
  cases hrec : slotRecordAt d.pcx k s.mem coArr offArr d.slot with
  | none =>
    dsimp only [SlotReadOut.ofRecord]
    framed_triple
  | some p =>
    rcases p with ⟨ek, val⟩
    simp only [SlotReadOut.ofRecord, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    by_cases heq : ek = d.target
    · subst heq
      simp only [↓reduceIte]
      framed_triple
    · rw [ite_eq_right heq]
      framed_triple
      refine False.elim (heq ?_)
      rename_i h1 h2 h3 h4 h5
      rcases ek with ⟨f1, c1, b1, s1, q1⟩
      rcases d with ⟨_, _, ⟨f2, c2, b2, s2, q2⟩⟩
      dsimp only at h1 h2 h3 h4 h5
      subst h1 h2 h3 h4 h5
      rfl

attribute [irreducible] checkSlotMatchGenProg

/-! ### 4. Closed non-vacuity witness -/

private theorem witness_pw_le_regW {N k w rExp regW : ℕ} (hw : w = 266369) (hr : 4 ≤ rExp)
    (hreg : regW = 2 ^ rExp) (hNk : N * k ≤ 2 ^ (rExp - 2)) :
    packedWords N k w ≤ regW := by
  have hpw : packedWords N k w ≤ N * k + 3 := by
    unfold packedWords
    exact Nat.add_le_add_right (Nat.div_le_of_le_mul (hw ▸ by omega)) 2
  have h3 : N * k + 3 ≤ 2 ^ (rExp - 2) + 2 ^ (rExp - 2) :=
    Nat.add_le_add hNk ((by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hreg_le : 2 ^ (rExp - 2) + 2 ^ (rExp - 2) ≤ 2 ^ rExp :=
    (Nat.two_mul _).symm.trans_le ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 2 ^ 2)).trans_eq
      ((Nat.pow_add 2 2 (rExp - 2)).symm.trans (congrArg (2 ^ ·) (by omega))))
  exact (hpw.trans (h3.trans hreg_le)).trans_eq hreg.symm

private theorem slotPayload_witness_fit {b powB powBH rExp regW offMeta offPop w : ℕ}
    (hb : b = 4162) (hpowB : powB = 2 ^ b) (hpowBH : powBH = 2 ^ (b / 2))
    (hrExp : rExp = 402) (hreg : regW = 2 ^ rExp) (hw : w = 266369)
    (hoffM : offMeta = 64 + 32 * regW) (hoffP : offPop = offMeta + 3 + 3 * regW) :
    Fits w (offPop + packedWords powB b w + packedWords (powB * b) b w +
      packedWords (powBH * b * b) b w) ∧ 64 + 32 * regW + 3 + 3 * regW ≤ offPop := by
  have h123 := (Nat.add_le_add_right (packedWords_add_le powB b (powB * b) b w)
    (packedWords (powBH * b * b) b w)).trans (div_add_packedWords_le _ 5 (powBH * b * b) b w)
  have hdiv := Nat.add_le_add_right
    (Nat.div_le_self (powB * b + (powB * b) * b + (powBH * b * b) * b + w - 1) w) (5 + 3)
  have hbh : powBH ≤ powB := by
    rw [hpowBH, hpowB]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have h3 : (powBH * b * b) * b ≤ powB * (b * b * b) := by
    rw [Nat.mul_assoc powBH b b, Nat.mul_assoc powBH (b * b) b]
    exact Nat.mul_le_mul_right _ hbh
  have hpow : powB * (b + b * b + b * b * b) ≤ 2 ^ (b + 40) := by
    rw [hpowB, Nat.pow_add]
    exact Nat.mul_le_mul_left _ (hb ▸ by decide)
  have hoff_le : offPop ≤ 2 ^ (rExp + 7) := by
    have h67 : 67 ≤ 2 ^ (rExp + 6) :=
      (by decide : 67 ≤ 2 ^ 7).trans (Nat.pow_le_pow_right two_pos (by omega))
    have h35 : 35 * 2 ^ rExp ≤ 2 ^ (rExp + 6) :=
      (Nat.mul_le_mul_right _ (by decide : 35 ≤ 2 ^ 6)).trans_eq
        ((Nat.pow_add 2 6 rExp).symm.trans (congrArg (2 ^ ·) (by omega)))
    have h2r : 2 ^ (rExp + 6) + 2 ^ (rExp + 6) = 2 ^ (rExp + 7) :=
      (Nat.two_mul _).symm.trans ((Nat.mul_comm 2 _).trans (Nat.pow_succ 2 (rExp + 6)).symm)
    have hpop : offPop = 67 + 35 * 2 ^ rExp := by
      rw [hoffP, hoffM, hreg]
      omega
    exact hpop ▸ (Nat.add_le_add h67 h35).trans_eq h2r
  rw [Nat.mul_assoc powB b b] at h123 hdiv
  have hpack_le : packedWords powB b w + packedWords (powB * b) b w +
      packedWords (powBH * b * b) b w ≤ 2 ^ (b + 40) + w + (5 + 3) := by
    have hdist : powB * (b + b * b + b * b * b) =
        powB * b + powB * (b * b) + powB * (b * b * b) := by
      rw [Nat.mul_add, Nat.mul_add]
    clear hpowB hpowBH hreg
    exact h123.trans (hdiv.trans (Nat.add_le_add_right
      ((by omega : powB * b + powB * (b * b) + powBH * b * b * b + w - 1 ≤
        powB * (b + b * b + b * b * b) + w).trans (Nat.add_le_add_right hpow w)) (5 + 3)))
  have h19 : w + (5 + 3) ≤ 2 ^ (rExp + 7) :=
    (hw ▸ by decide : w + (5 + 3) ≤ 2 ^ 19).trans (Nat.pow_le_pow_right two_pos (by omega))
  have h2r : 2 ^ (rExp + 7) + 2 ^ (rExp + 7) ≤ 2 ^ (b + 40) :=
    ((Nat.two_mul _).symm.trans ((Nat.mul_comm 2 _).trans
      (Nat.pow_succ 2 (rExp + 7)).symm)).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hadd := Nat.add_le_add hoff_le hpack_le
  rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_assoc (2 ^ (b + 40))] at hadd
  have hrhs := (Nat.add_le_add_left (Nat.add_le_add_left h19 _) _).trans_eq
    (Nat.add_left_comm (2 ^ (rExp + 7)) (2 ^ (b + 40)) (2 ^ (rExp + 7)))
  have h2b := hrhs.trans ((Nat.add_le_add_left h2r _).trans_eq
    ((Nat.two_mul _).symm.trans ((Nat.mul_comm 2 _).trans (Nat.pow_succ 2 (b + 40)).symm)))
  clear hpowB hpowBH hreg
  exact ⟨(hadd.trans h2b).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by omega : b + 41 < w)),
    by omega⟩

private theorem witness_page_le {ell w rExp regW c : ℕ} (hell : ell = 65) (hw : w = 266369)
    (hrExp : 402 ≤ rExp) (hreg : regW = 2 ^ rExp) (hc : c ≤ 3) :
    c * vbaPageBits ell / w + 2 ≤ 3 * regW := by
  unfold vbaPageBits
  rw [hell, hw, hreg]
  have hd : c * 2 ^ (3 * 65) / 266369 ≤ 2 ^ rExp :=
    (Nat.div_le_self _ _).trans (((Nat.mul_le_mul (by omega) le_rfl).trans_eq
      ((Nat.pow_add 2 2 195).symm.trans (congrArg (2 ^ ·) (by decide : 2 + 195 = 197)))).trans
      (Nat.pow_le_pow_right two_pos (by omega)))
  have h2 : 2 ≤ 2 * 2 ^ rExp := (by decide : 2 ≤ 2 * 2 ^ 0).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos (Nat.zero_le _)))
  exact (Nat.add_le_add hd h2).trans_eq (show 2 ^ rExp + 2 * 2 ^ rExp = 3 * 2 ^ rExp by
    rw [show (3 : ℕ) = 1 + 2 by decide, Nat.add_mul, Nat.one_mul])

private theorem witness_vbaEnv {b powB powBH rExp regW offMeta offPop ell w : ℕ}
    (hb : b = 4162) (hrExp : rExp = 402) (hreg : regW = 2 ^ rExp) (hell : ell = 65)
    (hw : w = 266369) (hoffM : offMeta = 64 + 32 * regW)
    (hfit_s : Fits w (offPop + packedWords powB b w +
      packedWords (powB * b) b w + packedWords (powBH * b * b) b w))
    (hoff_le : 64 + 32 * regW + 3 + 3 * regW ≤ offPop)
    {G offIdx inst : ℕ} (hG2 : 2 ≤ G) (hGb : G ≤ b / 2) (hGd : G ∣ 2 ^ (6 * ell))
    (hoff32 : offIdx + 3 ≤ 32) (hinst : inst < 3)
    (hdir : packedWords (1 * (2 ^ (6 * ell) / G)) (8 * ell) w ≤ regW) :
    let frp : FRTablesParams := ⟨0, offPop, offPop + packedWords powB b w,
      offPop + packedWords powB b w + packedWords (powB * b) b w, b, powB, powBH, w⟩
    VBAEnv w ⟨frp, G, ell, 1, 64 + offIdx * regW, regW, offMeta, inst, 1⟩ := by
  have hp1 : packedWords (1 * (2 * vbaPLocal ell)) (10 * ell) w ≤ regW := by
    refine witness_pw_le_regW hw (by omega) hreg ?_
    unfold vbaPLocal
    rw [one_mul, Nat.mul_assoc 2, Nat.mul_comm (2 ^ (4 * ell)), ← Nat.mul_assoc]
    have hmul : 2 * (10 * ell) ≤ 2 ^ 11 := hell ▸ by decide
    have hadd := ((Nat.mul_le_mul_right _ hmul).trans_eq (Nat.pow_add 2 11 (4 * ell)).symm)
    exact hadd.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hp2 : packedWords (1 * vbaPLocal ell) (64 * b) w ≤ regW := by
    refine witness_pw_le_regW hw (by omega) hreg ?_
    unfold vbaPLocal
    rw [one_mul]
    have h64 : 64 * b ≤ 2 ^ 19 := hb ▸ by decide
    exact ((Nat.mul_le_mul_left _ h64).trans_eq (Nat.pow_add 2 (4 * ell) 19).symm).trans
      (Nat.pow_le_pow_right two_pos (by omega))
  have hmaxP : 1 + 1 < 2 ^ (64 * b) :=
    (by decide : 1 + 1 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hcub : (1 + 1) * 2 ^ (6 * ell) < 2 ^ w :=
    ((Nat.mul_comm 2 _ ▸ (by decide : 1 + 1 = 2) ▸ rfl :
      (1 + 1) * 2 ^ (6 * ell) = 2 ^ (6 * ell) * 2).trans (Nat.pow_succ 2 (6 * ell)).symm).trans_lt
      (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have haux_fit : Fits w (0 + (64 + offIdx * regW) + 3 * regW) := hfit_s.of_le (by
    have hle : (offIdx + 3) * regW ≤ 32 * regW := Nat.mul_le_mul_right _ hoff32
    have hmul : offIdx * regW + 3 * regW = (offIdx + 3) * regW := (Nat.add_mul ..).symm
    clear hreg hrExp hb hell hw hfit_s hdir hp1 hp2 hmaxP hcub
    omega)
  have hmeta_fit : Fits w (0 + offMeta + ((inst + 1) * 1 * vbaPageBits ell) / w + 2) :=
    hfit_s.of_le (by
      have hpg := witness_page_le hell hw (by omega) hreg (c := (inst + 1) * 1) (by omega)
      clear hreg hrExp hb hell hw hfit_s hdir hp1 hp2 hmaxP hcub
      omega)
  let frp : FRTablesParams := ⟨0, offPop, offPop + packedWords powB b w,
    offPop + packedWords powB b w + packedWords (powB * b) b w, b, powB, powBH, w⟩
  let vp : VBAParams := ⟨frp, G, ell, 1, 64 + offIdx * regW, regW, offMeta, inst, 1⟩
  have hb_div : vp.frp.b ≤ 2 ^ vp.ell / 64 := by
    dsimp only [vp, frp]
    exact hb ▸ hell ▸ by decide
  refine ⟨rfl, ?_, ?_, ?_, hb_div, hG2, hGb, hGd, hinst, hmaxP, hcub, hdir, hp1, hp2, ?_, ?_⟩
  all_goals dsimp only [vp, frp]
  all_goals first
    | exact haux_fit
    | exact hmeta_fit
    | omega

private theorem witness_rc_ltp_env {b powB powBH rExp regW nExp pExp nMax offMeta offPop ell w : ℕ}
    (hb : b = 4162) (hrExp : rExp = 402) (hreg : regW = 2 ^ rExp) (hnExp : nExp = 390)
    (hpExp : pExp = 391) (hn : nMax = 2 ^ nExp) (hell : ell = 65) (hw : w = 266369)
    (hoffM : offMeta = 64 + 32 * regW) (hoffP : offPop = offMeta + 3 + 3 * regW)
    (hfit_s : Fits w (offPop + packedWords powB b w + packedWords (powB * b) b w +
      packedWords (powBH * b * b) b w)) :
    let frp : FRTablesParams := ⟨0, offPop, offPop + packedWords powB b w,
      offPop + packedWords powB b w + packedWords (powB * b) b w, b, powB, powBH, w⟩
    let rc : SlotRouterCtx := ⟨0, w, nMax, ell, pExp, 64, regW, 1⟩
    SlotRouterEnv w rc ∧ LevelTabsEnv w ⟨frp, rc.offReg 1, rc.ell⟩ := by
  let p1 := packedWords powB b w
  let p2 := packedWords (powB * b) b w
  let frp : FRTablesParams := ⟨0, offPop, offPop + p1, offPop + p1 + p2, b, powB, powBH, w⟩
  let rc : SlotRouterCtx := ⟨0, w, nMax, ell, pExp, 64, regW, 1⟩
  have hreg_nMax : packedWords nMax 1 w ≤ regW :=
    witness_pw_le_regW hw (by omega) hreg (by
      rw [hn, mul_one]
      exact Nat.pow_le_pow_right two_pos (by omega))
  have hpw_sm : ∀ {N k : ℕ}, N * k ≤ 2600 → packedWords N k w ≤ regW := fun h =>
    witness_pw_le_regW hw (by omega) hreg (h.trans ((by decide : 2600 ≤ 2 ^ 12).trans
      (Nat.pow_le_pow_right two_pos (by omega))))
  have hn_lt : nMax < 2 ^ pExp :=
    hn ▸ (congrArg (2 ^ ·) (by omega : nExp + 1 = pExp) ▸
      Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self nExp))
  have hz1_le : 1 * 2 ^ (6 * ell) ≤ nMax :=
    hn ▸ (one_mul (2 ^ (6 * ell))).symm ▸ Nat.pow_le_pow_right two_pos (by omega)
  have hcub_lt : (1 + 1) * 2 ^ (6 * ell) < 2 ^ w :=
    ((Nat.mul_comm 2 _ ▸ (by decide : 1 + 1 = 2) ▸ rfl :
      (1 + 1) * 2 ^ (6 * ell) = 2 ^ (6 * ell) * 2).trans (Nat.pow_succ 2 (6 * ell)).symm).trans_lt
      (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have hz2_eq : rc.z2Cap = 0 := by
    dsimp only [rc, SlotRouterCtx.z2Cap, SlotRouterCtx.z1Slots]
    rw [hn, hell, one_mul, show 6 * 65 = nExp by omega, Nat.sub_self]
  have haux_end : Fits w (0 + 64 + 32 * regW) := hfit_s.of_le (by
    clear hreg hrExp hn hfit_s hn_lt hz1_le hcub_lt
    omega)
  have hr_cub := hpw_sm (hell ▸ (by decide : 1 * (8 * 65) ≤ 2600))
  have hr_ptr := hpw_sm (hpExp ▸ (by decide : 1 * 391 ≤ 2600))
  have hrc_z2p : packedWords rc.z2Cap rc.ptrB w ≤ regW :=
    hz2_eq ▸ witness_pw_le_regW hw (by omega) hreg ((Nat.zero_mul rc.ptrB).symm ▸ Nat.zero_le _)
  have hrc_z2e : packedWords rc.z2Cap (6 * rc.ell) w ≤ regW :=
    hz2_eq ▸ witness_pw_le_regW hw (by omega) hreg
      ((Nat.zero_mul (6 * rc.ell)).symm ▸ Nat.zero_le _)
  have hrc : SlotRouterEnv w rc := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, hn_lt, hz1_le, hcub_lt, ?_, haux_end, hreg_nMax, hr_cub, hr_ptr,
      hrc_z2p, hrc_z2e⟩
    all_goals dsimp only [rc]
    all_goals
      clear hreg hrExp hn hfit_s hn_lt hz1_le hcub_lt
      omega
  have hltp : LevelTabsEnv w ⟨frp, rc.offReg 1, rc.ell⟩ := by
    refine ⟨rfl, ?_, ?_, ?_, hfit_s.of_le ?_⟩
    all_goals dsimp only [frp, rc, SlotRouterCtx.offReg]
    all_goals
      have hpw : packedWords (ell + 2) ell w ≤ regW := by
        rw [hell, hw, hreg]
        exact (by decide : packedWords (65 + 2) 65 266369 ≤ 2 ^ 7).trans
          (Nat.pow_le_pow_right two_pos (by omega))
      clear hreg hrExp hn hfit_s hn_lt hz1_le hcub_lt
      omega
  exact ⟨hrc, hltp⟩

private theorem slotPayload_witness_pre
    {b powB powBH rExp regW nExp pExp nMax offMeta offPop ell w : ℕ}
    (hb : b = 4162) (hpowB : powB = 2 ^ b) (hpowBH : powBH = 2 ^ (b / 2))
    (hrExp : rExp = 402) (hreg : regW = 2 ^ rExp) (hnExp : nExp = 390) (hpExp : pExp = 391)
    (hn : nMax = 2 ^ nExp) (hell : ell = 65) (hw : w = 266369) (hoffM : offMeta = 64 + 32 * regW)
    (hoffP : offPop = offMeta + 3 + 3 * regW) :
    let p1 := packedWords powB b w
    let p2 := packedWords (powB * b) b w
    let p3 := packedWords (powBH * b * b) b w
    let frp : FRTablesParams := ⟨0, offPop, offPop + p1, offPop + p1 + p2, b, powB, powBH, w⟩
    let rc : SlotRouterCtx := ⟨0, w, nMax, ell, pExp, 64, regW, 1⟩
    let pcx : SlotPayloadCtx := ⟨frp, rc, ⟨1, 2, 2, 1⟩,
      ⟨offMeta + 3, 1, offMeta + 3 + regW, 1, offMeta + 3 + 2 * regW, offMeta⟩⟩
    let s₀ : Memory.State := ⟨fun _ => 0, offPop + p1 + p2 + p3⟩
    SlotPayloadPre w pcx s₀ ∧ Memory.WellFormed w s₀ ∧ Disjoint (pcx.ltp).region frp.allRegion ∧
      offMeta + 3 + 3 * regW ≤ offPop := by
  let p1 := packedWords powB b w
  let p2 := packedWords (powB * b) b w
  let p3 := packedWords (powBH * b * b) b w
  let frp : FRTablesParams := ⟨0, offPop, offPop + p1, offPop + p1 + p2, b, powB, powBH, w⟩
  let rc : SlotRouterCtx := ⟨0, w, nMax, ell, pExp, 64, regW, 1⟩
  let pcx : SlotPayloadCtx := ⟨frp, rc, ⟨1, 2, 2, 1⟩,
    ⟨offMeta + 3, 1, offMeta + 3 + regW, 1, offMeta + 3 + 2 * regW, offMeta⟩⟩
  obtain ⟨hfit_s, hoff_le⟩ := slotPayload_witness_fit hb hpowB hpowBH hrExp hreg hw hoffM hoffP
  obtain ⟨hrc, hltp⟩ := witness_rc_ltp_env hb hrExp hreg hnExp hpExp hn hell hw hoffM hoffP hfit_s
  have hdir2 : packedWords (1 * (2 ^ (6 * ell) / 2)) (8 * ell) w ≤ regW := by
    refine witness_pw_le_regW (rExp := rExp) hw (by omega) hreg ?_
    have hdiv : 2 ^ (6 * ell) / 2 = 2 ^ (nExp - 1) := by
      rw [show 6 * ell = (nExp - 1) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    rw [one_mul, hdiv]
    exact ((Nat.mul_le_mul_left _ (hell ▸ (by decide : 8 * 65 ≤ 2 ^ 10))).trans_eq
      (Nat.pow_add 2 (nExp - 1) 10).symm).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hv0 : frp.Valid (offPop + p1 + p2 + p3) := by
    refine ⟨?_, ?_, ?_, hpowB, hpowBH, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
    all_goals dsimp only [frp]
    all_goals first
      | exact hb ▸ by decide
      | (clear hreg hrExp hn hpowB hpowBH hfit_s hdir2
         omega)
  have hle1 : packedWords nMax 1 w ≤ regW := hrc.reg_nMax_1
  have hle4 : packedWords (4 * nMax) 1 w ≤ regW :=
    witness_pw_le_regW (rExp := rExp) hw (by omega) hreg (by
      have hmul : 4 * nMax ≤ 2 ^ 2 * 2 ^ nExp := Nat.mul_le_mul_left _ (hn ▸ le_rfl)
      rw [mul_one]
      exact (hmul.trans_eq (Nat.pow_add 2 2 nExp).symm).trans
        (Nat.pow_le_pow_right two_pos (by omega : 2 + nExp ≤ rExp - 2)))
  have hpg := witness_page_le hell hw (by omega) hreg (c := 3 * 1) (by decide)
  have hvba {offIdx inst : ℕ} (hoff : offIdx + 3 ≤ 32) (hi : inst < 3) :=
    witness_vbaEnv hb hrExp hreg hell hw hoffM hfit_s hoff_le (by decide) (by omega)
      (dvd_pow_self 2 (by omega)) hoff hi hdir2
  have hpre : SlotPayloadPre w pcx ⟨fun _ => 0, offPop + p1 + p2 + p3⟩ := by
    refine ⟨⟨hrc, hltp, hvba (by decide) (by decide), hvba (by decide) (by decide),
      hvba (by decide) (by decide), rfl, ?_, ?_, ?_⟩, hv0, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only [pcx, rc, frp, SlotRouterCtx.offReg]
    all_goals first
      | exact hw ▸ by decide
      | decide
      | (clear hreg hrExp hn hpowB hpowBH hfit_s hdir2 hv0
         omega)
  have hdisj : Disjoint (pcx.ltp).region frp.allRegion := Set.disjoint_left.mpr fun a ha hfr => by
    simp only [LevelTabsParams.region, FRTablesParams.allRegion, FRTablesParams.popRegion,
      FRTablesParams.selRegion, FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico] at ha hfr
    dsimp only [pcx, SlotPayloadCtx.ltp, frp, rc, SlotRouterCtx.offReg] at ha hfr
    have hlt_pw : packedWords (ell + 2) ell w ≤ 2 * regW := by
      rw [hell, hw, hreg]
      exact (by decide : packedWords (65 + 2) 65 266369 ≤ 2 ^ 7).trans
        ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_mul_of_pos_left _ (by decide)))
    clear hreg hrExp hn hpowB hpowBH hfit_s hdir2 hv0 hle1 hle4 hpg hpre
    rcases hfr with (h | h) | h <;> omega
  exact ⟨hpre, ⟨hfit_s, fun _ => Nat.two_pow_pos _⟩, hdisj, hoffM ▸ hoff_le⟩

private theorem witness_zero_below {frp : FRTablesParams} {ltp : LevelTabsParams}
    {s₀ t₁ t₂ : Memory.State} {rExp regW offPop ell w : ℕ} (hfrp_pop : frp.offPop = offPop)
    (hfrp_sel : frp.offSel = offPop + packedWords frp.powB frp.b w)
    (hfrp_kick : frp.offKick =
      offPop + packedWords frp.powB frp.b w + packedWords (frp.powB * frp.b) frp.b w)
    (hfrp_b : frp.base = 0) (hfrp_w : frp.w = w) (hltp_eq : ltp = ⟨frp, 64 + 1 * regW, ell⟩)
    (hell : ell = 65) (hw : w = 266369) (hmod₁ : Memory.Modifies frp.allRegion s₀ t₁)
    (hmod₂ : Memory.Modifies ltp.region t₁ t₂) (hfr₁ : t₁.frontier = s₀.frontier)
    (hs₀_fr : offPop + packedWords frp.powB frp.b w +
      packedWords (frp.powB * frp.b) frp.b w ≤ s₀.frontier)
    (hrExp : 402 ≤ rExp) (hreg_eq : regW = 2 ^ rExp)
    {a : ℕ} (ha_lt : a < offPop) (ha_not_lvl : ¬(64 + regW ≤ a ∧ a < 64 + 2 * regW)) :
    t₂.mem a = s₀.mem a := by
  have hnot_fr : a ∉ frp.allRegion := fun hfr => by
    simp only [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
      FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico] at hfr
    rcases hfr with (h | h) | h <;> omega
  have hnot_lvl : a ∉ ltp.region := fun hl => by
    simp only [LevelTabsParams.region, hltp_eq, Set.mem_Ico] at hl
    have hpw : packedWords (ell + 2) ell frp.w ≤ regW := by
      rw [hfrp_w, hell, hw, hreg_eq]
      exact (by decide : packedWords (65 + 2) 65 266369 ≤ 2 ^ 7).trans
        (Nat.pow_le_pow_right two_pos (by omega))
    clear hreg_eq
    omega
  have ha_fr : a < s₀.frontier := ha_lt.trans_le (by omega)
  exact (hmod₂.mem_eq_of_not_mem (hfr₁ ▸ ha_fr) hnot_lvl).trans
    (hmod₁.mem_eq_of_not_mem ha_fr hnot_fr)

private theorem witness_vba_zero {w regW offPop : ℕ} {vp : VBAParams} {mem : ℕ → ℕ}
    (hw_eq : vp.frp.w = w) (henv : VBAEnv w vp)
    (hz : ∀ a, a < offPop → ¬(64 + regW ≤ a ∧ a < 64 + 2 * regW) → mem a = 0)
    (hbase : vp.frp.base = 0) (hinst : vp.instIdx < 3) (haux0 : 64 + 2 * regW ≤ vp.offAux)
    (haux1 : vp.offAux + 3 * vp.regWords ≤ offPop) :
    VarBitArrayRep vp (fun _ => MiniArray.init 0) mem :=
  vbaRep_of_zero (hw_eq ▸ henv) ⟨hz _ (by omega) (by omega), hz _ (by omega) (by omega)⟩
    fun _ ha => hz _ (by omega) (by omega)

private theorem slotPayload_witness {b powB powBH rExp regW nExp pExp nMax offMeta offPop ell w : ℕ}
    (hb : b = 4162) (hpowB : powB = 2 ^ b) (hpowBH : powBH = 2 ^ (b / 2))
    (hrExp : rExp = 402) (hreg : regW = 2 ^ rExp) (hnExp : nExp = 390) (hpExp : pExp = 391)
    (hn : nMax = 2 ^ nExp) (hell : ell = 65) (hw : w = 266369) (hoffM : offMeta = 64 + 32 * regW)
    (hoffP : offPop = offMeta + 3 + 3 * regW) :
    let p1 := packedWords powB b w
    let p2 := packedWords (powB * b) b w
    let frp : FRTablesParams := ⟨0, offPop, offPop + p1, offPop + p1 + p2, b, powB, powBH, w⟩
    let rc : SlotRouterCtx := ⟨0, w, nMax, ell, pExp, 64, regW, 1⟩
    let pcx : SlotPayloadCtx := ⟨frp, rc, ⟨1, 2, 2, 1⟩,
      ⟨offMeta + 3, 1, offMeta + 3 + regW, 1, offMeta + 3 + 2 * regW, offMeta⟩⟩
    ∃ (t : Memory.State),
      SlotPayloadPre w pcx t ∧ FRTablesRep pcx.frp t.mem ∧ LevelTabsRep pcx.ltp 2 t.mem ∧
      VarBitArrayRep pcx.coVBA (fun _ => MiniArray.init 0) t.mem ∧
      VarBitArrayRep pcx.offVBA (fun _ => MiniArray.init 0) t.mem ∧
      Memory.FramedTriple w t (readSlotEKGenProg (pcx, 0)) 32 ∅ (fun res s' =>
        s' = t ∧ res = SlotReadOut.ofRecord none ∧ res.val < 2 ^ pcx.arrs.valBits) ∧
      Memory.FramedTriple w t (checkSlotMatchGenProg ⟨pcx, 0, ⟨0, 0, 0, 0, 0⟩⟩) 32 ∅
        (fun res s' => s' = t ∧ res = none) := by
  let p1 := packedWords powB b w
  let p2 := packedWords (powB * b) b w
  let p3 := packedWords (powBH * b * b) b w
  let frp : FRTablesParams := ⟨0, offPop, offPop + p1, offPop + p1 + p2, b, powB, powBH, w⟩
  let rc : SlotRouterCtx := ⟨0, w, nMax, ell, pExp, 64, regW, 1⟩
  let pcx : SlotPayloadCtx := ⟨frp, rc, ⟨1, 2, 2, 1⟩,
    ⟨offMeta + 3, 1, offMeta + 3 + regW, 1, offMeta + 3 + 2 * regW, offMeta⟩⟩
  obtain ⟨hpre0, hwf0, hdisj, hoff_le⟩ :=
    slotPayload_witness_pre hb hpowB hpowBH hrExp hreg hnExp hpExp hn hell hw hoffM hoffP
  obtain ⟨_, t₁, _, _, _, hmod₁, hfr₁, hwf₁, hrep₁⟩ := (framedTriple_initFRTablesGen frp
    ⟨fun _ => 0, offPop + p1 + p2 + p3⟩ hwf0 hpre0.frpValid).exists_eq
  have hpre₁ : SlotPayloadPre w pcx t₁ := slotPayloadPre_mono hfr₁.symm.le hpre0
  have hltp_pre₁ : LevelTabsPre w pcx.ltp t₁ := (vbaPre_of_pre hpre₁ (Nat.zero_lt_succ 0)).2.2
  obtain ⟨_, t₂, _, _, _, hmod₂, hlvl₂, hfr₂, _, hrep₂⟩ :=
    (framedTriple_initLevelTabsGen (k := 2) hltp_pre₁ hrep₁ hwf₁ hdisj).exists_eq
  have hpre₂ : SlotPayloadPre w pcx t₂ := slotPayloadPre_mono hfr₂.symm.le hpre₁
  have hs₀_fr : offPop + p1 + p2 ≤ ({ mem := fun _ => 0, frontier := offPop + p1 + p2 + p3 } :
      Memory.State).frontier := Nat.le_add_right _ p3
  have hz {a : ℕ} (ha_lt : a < offPop) (hnl : ¬(64 + regW ≤ a ∧ a < 64 + 2 * regW)) :
      t₂.mem a = 0 :=
    witness_zero_below (ltp := pcx.ltp) rfl rfl rfl rfl rfl rfl hell hw hmod₁ hmod₂ hfr₁ hs₀_fr
      (by omega) hreg ha_lt hnl
  have hreg_ge : 2 ≤ regW := hreg ▸ Nat.le_self_pow (by omega) 2
  clear hreg hrExp
  let zeroCo : ℕ → MiniArray ℕ pcx.dims.coDepthG := fun _ => MiniArray.init 0
  let zeroOff : ℕ → MiniArray ℕ pcx.dims.baseG := fun _ => MiniArray.init 0
  have hco_rep : VarBitArrayRep pcx.coVBA zeroCo t₂.mem := by
    refine witness_vba_zero rfl hpre₂.env.coEnv (fun _ => hz) rfl ?_ ?_ ?_
    all_goals dsimp only [SlotPayloadCtx.coVBA, SlotRouterCtx.offReg, pcx, rc]
    all_goals first | decide | omega
  have hoff_rep : VarBitArrayRep pcx.offVBA zeroOff t₂.mem := by
    refine witness_vba_zero rfl hpre₂.env.offEnv (fun _ => hz) rfl ?_ ?_ ?_
    all_goals dsimp only [SlotPayloadCtx.offVBA, SlotRouterCtx.offReg, pcx, rc]
    all_goals first | decide | omega
  have hwo0 : wordOffset 1 w 0 = 0 := by
    simp only [wordOffset, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
  have hocc0 : readPacked (0 + (offMeta + 3 + 2 * regW)) 1 w t₂.mem 0 = 0 := by
    refine readPacked_zero ?_ ?_
    · rw [hwo0]
      exact hz (by omega) (by omega)
    · rw [hwo0]
      exact hz (by omega) (by omega)
  have h0_lt : 0 < pcx.rc.nMax := (Nat.two_pow_pos nExp).trans_eq hn.symm
  have hrec0 : slotRecordAt pcx 2 t₂.mem zeroCo zeroOff 0 = none := by
    unfold slotRecordAt
    rw [dite_eq_left ⟨h0_lt, Nat.zero_lt_succ 1, Nat.zero_lt_succ 1, Nat.zero_lt_succ 0⟩,
      ite_eq_left hocc0]
  have hft1 := readSlotEKGenProg_framedTriple hpre₂ hrep₂ hlvl₂ hco_rep hoff_rep (slot := 0) h0_lt
  have hft2 := checkSlotMatchGenProg_framedTriple (d := ⟨pcx, 0, ⟨0, 0, 0, 0, 0⟩⟩)
    hpre₂ hrep₂ hlvl₂ hco_rep hoff_rep h0_lt
  dsimp only at hft2
  simp only [hrec0] at hft1 hft2
  exact ⟨t₂, hpre₂, hrep₂, hlvl₂, hco_rep, hoff_rep, hft1, hft2⟩

/-- Closed non-vacuity check inhabiting `SlotPayloadPre` and exercising both
`readSlotEKGenProg_framedTriple` and `checkSlotMatchGenProg_framedTriple` over initialized
`FRTablesRep`, `LevelTabsRep`, and `VarBitArrayRep`. -/
private example :
    let b := 4162
    let regW := 2 ^ 402
    let offMeta := 64 + 32 * regW
    let offPop := offMeta + 3 + 3 * regW
    let p1 := packedWords (2 ^ b) b 266369
    let p2 := packedWords (2 ^ b * b) b 266369
    let frp : FRTablesParams :=
      ⟨0, offPop, offPop + p1, offPop + p1 + p2, b, 2 ^ b, 2 ^ (b / 2), 266369⟩
    let rc : SlotRouterCtx := ⟨0, 266369, 2 ^ 390, 65, 391, 64, regW, 1⟩
    let pcx : SlotPayloadCtx := ⟨frp, rc, ⟨1, 2, 2, 1⟩,
      ⟨offMeta + 3, 1, offMeta + 3 + regW, 1, offMeta + 3 + 2 * regW, offMeta⟩⟩
    ∃ (t : Memory.State),
      SlotPayloadPre 266369 pcx t ∧ FRTablesRep pcx.frp t.mem ∧ LevelTabsRep pcx.ltp 2 t.mem ∧
      VarBitArrayRep pcx.coVBA (fun _ => MiniArray.init 0) t.mem ∧
      VarBitArrayRep pcx.offVBA (fun _ => MiniArray.init 0) t.mem ∧
      Memory.FramedTriple 266369 t (readSlotEKGenProg (pcx, 0)) 32 ∅ (fun res s' =>
        s' = t ∧ res = SlotReadOut.ofRecord none ∧ res.val < 2 ^ pcx.arrs.valBits) ∧
      Memory.FramedTriple 266369 t (checkSlotMatchGenProg ⟨pcx, 0, ⟨0, 0, 0, 0, 0⟩⟩) 32 ∅
        (fun res s' => s' = t ∧ res = none) :=
  slotPayload_witness rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
