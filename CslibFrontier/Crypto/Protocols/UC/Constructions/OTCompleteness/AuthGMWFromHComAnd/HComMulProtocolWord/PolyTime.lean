/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.Hybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# State Codecs, Layout Polytime, and Loop Oracle-PPT Helpers for `hComMulHybridWord`

Internal proof-support module (privately imported by `AuthGMWFromHComAnd.HComMulProtocolWord` and
`HComMulProtocolWord.NetPPT`, #1212). Defines total `Decoder` codecs for `MulP0WordState`,
`MulP1WordState`, `HComMulHybridWordState`, and `CheckLoopRes`; proves polynomial-time certificates
for the `HComMulLayout` parameter/slot/linear-opening helpers, `xorRange`, `allNat`,
`lookupMulReq`, and reply extractors; and certifies the six recursive `HComMulProtocol` subroutine
loops as uniform strict oracle PPT over `hetMultiPartyInterface hcomMulSubPartyPort` via
`IsOraclePPTOn.iterateWith_of_bounded_growth`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.encMulP0WordState`,
  `mulP0WordStateDecoder`, `encMulP1WordState`, `mulP1WordStateDecoder`,
  `encHComMulHybridWordState`, `hcomMulHybridWordStateDecoder`: total framed binary codecs for the
  association-list hybrid states.
* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.encCheckLoopRes`, `checkLoopResDecoder`,
  `checkLoopResEquiv`: total binary codec for `CheckLoopRes`.
* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.mulPartyIface`, `mulLow`: shorthand for
  `hetMultiPartyInterface hcomMulSubPartyPort` and `ProbOracleComp.lowerWith mulPartyIface`.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.computable_mulOTLen_unary`,
  `computable_mulExtCap`: polynomial-time parameter schedules.
* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.mulOppt_commitListLoop`,
  `mulOppt_pollCommitsLoop`, `mulOppt_openCheckPairLoop`, `mulOppt_checkRecvLoop`,
  `mulOppt_openB2Loop`, `mulOppt_verifyB2Loop`: uniform strict oracle-PPT certificates for all six
  `HComMulProtocol` loops.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString

/-! ### Encoding abbreviations and state / loop-result codecs -/

/-- Framed list encoding of binary slot indices `List ℕ`. -/
abbrev encSlotList : List ℕ ↪ List Bool := encList encNat

/-- Silent-option encoding of `Option HComAndOutput`. -/
abbrev encOptAndOut : Option HComAndOutput ↪ List Bool := encSilentOption encHComAndOutput

/-- Silent-option encoding of `Option (OTOutput (List Bool))`. -/
abbrev encOptOTOut : Option (OTOutput (List Bool)) ↪ List Bool := encSilentOption encOTBitsOutput

/-- Silent-option encoding of `Option Bool`. -/
abbrev encOptBool : Option Bool ↪ List Bool := encSilentOption encBool

/-- Silent-option encoding of `Option (List Bool)`. -/
abbrev encOptBits : Option (List Bool) ↪ List Bool := encSilentOption encBits

/-- Silent-option encoding of `Option MulSpec`. -/
abbrev encOptMulSpec : Option MulSpec ↪ List Bool := encSilentOption encMulSpec

/-- Framed association-list encoding of `List (ℕ × MulSpec)`. -/
abbrev encReqList : List (ℕ × MulSpec) ↪ List Bool := encList (encProd encNat encMulSpec)

/-- Unary `FinEnum` encoding of `Fin 2`. -/
abbrev encFin2 : Fin 2 ↪ List Bool := encFinEnum (Fin 2)

/-- Unary `FinEnum` encoding of `Fin 3`. -/
abbrev encFin3 : Fin 3 ↪ List Bool := encFinEnum (Fin 3)

/-- Total framed binary encoding and decoder for `MulP0WordState`. -/
dec_structure encMulP0WordState mulP0WordStateDecoder : MulP0WordState where
  bits : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  req : (Decoder.list (Decoder.nat.pair mulSpecDecoder)),
  rBit : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  otData : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair (Decoder.bits.pair Decoder.bits))),
  chal1Done : (Decoder.list (Decoder.nat.pair Decoder.nat)),
  chal2 : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bits)),
  sessOk : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  beaverD : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  beaverU : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  outShare : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  aborted : (Decoder.list Decoder.nat)

/-- Total framed binary encoding and decoder for `MulP1WordState`. -/
dec_structure encMulP1WordState mulP1WordStateDecoder : MulP1WordState where
  bits : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  req : (Decoder.list (Decoder.nat.pair mulSpecDecoder)),
  choice : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  recvV : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bits)),
  ready0 : (Decoder.list (Decoder.nat.pair Decoder.nat)),
  chal1 : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bits)),
  check1Ok : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  check2Ok : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  beaverE : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  beaverV : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  outShare : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  aborted : (Decoder.list Decoder.nat)

/-- Total framed binary encoding and decoder for `HComMulHybridWordState`. -/
dec_structure encHComMulHybridWordState hcomMulHybridWordStateDecoder :
    HComMulHybridWordState where
  p0 : mulP0WordStateDecoder,
  p1 : mulP1WordStateDecoder

/-- Right-nested sum encoding, total decoder, and sum equivalence for `CheckLoopRes`. -/
dec_inductive encCheckLoopRes checkLoopResDecoder checkLoopResEquiv : CheckLoopRes where
  | waiting
  | passed : Decoder.bits
  | failed

/-- Imported `Fin 2`-channel word interface of `hComMulHybridWord`. -/
noncomputable abbrev mulPartyIface : WordInterface MulPartySpec :=
  hetMultiPartyInterface hcomMulSubPartyPort

/-- Lower a `MulPartySpec` computation to a `Fin 2`-channel word-oracle computation. -/
noncomputable abbrev mulLow {α : Type} (lim : ℕ) (p : ProbOracleComp MulPartySpec α) :
    FunctionOracleComp (Fin 2) α :=
  ProbOracleComp.lowerWith mulPartyIface lim p

/-! ### Parameter-schedule, slot, and linear-opening polytime lemmas -/

/-- `mulCheckReps` is polynomial-time from unary `κ` to unary. -/
theorem computable_mulCheckReps_unary {α : Type} {ea : α ↪ List Bool} {κ : α → ℕ}
    (hκ : ComputableInPolyTime κ ea encUnary) :
    ComputableInPolyTime (fun x => mulCheckReps (κ x)) ea encUnary :=
  ComputableInPolyTime.unary_add' hκ (.const 1)

/-- `mulOTLen` is polynomial-time from unary `κ` to unary. -/
theorem computable_mulOTLen_unary {α : Type} {ea : α ↪ List Bool} {κ : α → ℕ}
    (hκ : ComputableInPolyTime κ ea encUnary) :
    ComputableInPolyTime (fun x => mulOTLen (κ x)) ea encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (.const 2) (computable_mulCheckReps_unary hκ)) (.const 1)

/-- `mulSlotStride` is polynomial-time from unary `κ` to binary `encNat`. -/
theorem computable_mulSlotStride_bin {α : Type} {ea : α ↪ List Bool} {κ : α → ℕ}
    (hκ : ComputableInPolyTime κ ea encUnary) :
    ComputableInPolyTime (fun x => mulSlotStride (κ x)) ea encNat :=
  ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' (.const 1)
    (ComputableInPolyTime.unary_mul' (computable_mulCheckReps_unary hκ)
      (ComputableInPolyTime.unary_mul' (.const 2) (computable_mulOTLen_unary hκ))))

/-- `mulExtCap cap` is polynomial-time from unary `κ` to binary `encNat` whenever `cap` is. -/
theorem computable_mulExtCap {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (mulExtCap cap) encUnary encNat :=
  ComputableInPolyTime.binary_add' hcap
    (ComputableInPolyTime.binary_mul' hcap (computable_mulSlotStride_bin .id'))

private theorem computable_twoOTLen_bin {α : Type} {ea : α ↪ List Bool} {κ : α → ℕ}
    (hκ : ComputableInPolyTime κ ea encUnary) :
    ComputableInPolyTime (fun x => 2 * mulOTLen (κ x)) ea encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_mul' (.const 2) (computable_mulOTLen_unary hκ))

private theorem computable_twoK_bin {α : Type} {ea : α ↪ List Bool} {κ : α → ℕ}
    (hκ : ComputableInPolyTime κ ea encUnary) :
    ComputableInPolyTime (fun x => 2 * mulCheckReps (κ x)) ea encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_mul' (.const 2) (computable_mulCheckReps_unary hκ))

/-- `slotR` is polynomial-time with binary `c, mId` and unary `κ`. -/
theorem computable_slotR_with {α : Type} {ea : α ↪ List Bool} {c κ mId : α → ℕ}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) :
    ComputableInPolyTime (fun x => slotR (c x) (κ x) (mId x)) ea encNat :=
  ComputableInPolyTime.binary_add' hc
    (ComputableInPolyTime.binary_mul' hm (computable_mulSlotStride_bin hκ))

/-- `slotChoiceC` is polynomial-time with binary `c, mId, j` and unary `κ`. -/
theorem computable_slotChoiceC_with {α : Type} {ea : α ↪ List Bool} {c κ mId j : α → ℕ}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat) :
    ComputableInPolyTime (fun x => slotChoiceC (c x) (κ x) (mId x) (j x)) ea encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (computable_slotR_with hc hκ hm) (.const 1))
    (ComputableInPolyTime.binary_mul' hj (computable_twoOTLen_bin hκ))

/-- `slotMaskR` is polynomial-time with binary `c, mId, j, t` and unary `κ`. -/
theorem computable_slotMaskR_with {α : Type} {ea : α ↪ List Bool} {c κ mId j t : α → ℕ}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (ht : ComputableInPolyTime t ea encNat) :
    ComputableInPolyTime (fun x => slotMaskR (c x) (κ x) (mId x) (j x) (t x)) ea encNat :=
  ComputableInPolyTime.binary_add' (computable_slotChoiceC_with hc hκ hm hj) ht

/-- `slotMaskU` is polynomial-time with binary `c, mId, j, t` and unary `κ`. -/
theorem computable_slotMaskU_with {α : Type} {ea : α ↪ List Bool} {c κ mId j t : α → ℕ}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (ht : ComputableInPolyTime t ea encNat) :
    ComputableInPolyTime (fun x => slotMaskU (c x) (κ x) (mId x) (j x) (t x)) ea encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (computable_slotChoiceC_with hc hκ hm hj)
      (computable_twoK_bin hκ)) ht

/-- `slotRecvV` is polynomial-time with binary `c, mId, j, t` and unary `κ`. -/
theorem computable_slotRecvV_with {α : Type} {ea : α ↪ List Bool} {c κ mId j t : α → ℕ}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (ht : ComputableInPolyTime t ea encNat) :
    ComputableInPolyTime (fun x => slotRecvV (c x) (κ x) (mId x) (j x) (t x)) ea encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (computable_slotChoiceC_with hc hκ hm hj) (.const 1)) ht

private theorem slotListCons {α : Type} {ea : α ↪ List Bool} {a : α → ℕ} {l : α → List ℕ}
    (ha : ComputableInPolyTime a ea encNat) (hl : ComputableInPolyTime l ea encSlotList) :
    ComputableInPolyTime (fun x => a x :: l x) ea encSlotList := by
  realize_ppt

private theorem slotListAppend {α : Type} {ea : α ↪ List Bool} {l₁ l₂ : α → List ℕ}
    (h₁ : ComputableInPolyTime l₁ ea encSlotList) (h₂ : ComputableInPolyTime l₂ ea encSlotList) :
    ComputableInPolyTime (fun x => l₁ x ++ l₂ x) ea encSlotList := by
  realize_ppt

private theorem slotListOpt {α : Type} {ea : α ↪ List Bool} {b : α → Bool} {a : α → ℕ}
    (hb : ComputableInPolyTime b ea encBool) (ha : ComputableInPolyTime a ea encNat) :
    ComputableInPolyTime (fun x => if b x then [a x] else []) ea encSlotList := by
  realize_ppt

private theorem slotListCond {α : Type} {ea : α ↪ List Bool} {b : α → Bool} {l : α → List ℕ}
    (hb : ComputableInPolyTime b ea encBool) (hl : ComputableInPolyTime l ea encSlotList) :
    ComputableInPolyTime (fun x => if b x then l x else []) ea encSlotList := by
  realize_ppt

/-- `linY1` is polynomial-time with binary `c, mId, j` and unary `κ, t`. -/
theorem computable_linY1_with {α : Type} {ea : α ↪ List Bool}
    {c κ mId j t : α → ℕ} {e : α → Bool}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (ht : ComputableInPolyTime t ea encUnary) (he : ComputableInPolyTime e ea encBool) :
    ComputableInPolyTime (fun x => linY1 (c x) (κ x) (mId x) (j x) (t x) (e x)) ea encSlotList :=
  slotListCons
    (computable_slotMaskR_with hc hκ hm hj (ComputableInPolyTime.unary_to_binary.comp ht))
    (slotListOpt he (computable_slotR_with hc hκ hm))

/-- `linA1` is polynomial-time with binary `c, mId, j` and unary `κ, t`. -/
theorem computable_linA1_with {α : Type} {ea : α ↪ List Bool}
    {c κ mId j t : α → ℕ} {e : α → Bool}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (ht : ComputableInPolyTime t ea encUnary) (he : ComputableInPolyTime e ea encBool) :
    ComputableInPolyTime (fun x => linA1 (c x) (κ x) (mId x) (j x) (t x) (e x)) ea encSlotList :=
  slotListCons
    (computable_slotMaskU_with hc hκ hm hj
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' ht (.const 1))))
    (slotListOpt he (computable_slotMaskU_with hc hκ hm hj (.const 0)))

/-- `linY2` is polynomial-time with binary `c, mId, j` and unary `κ, t`. -/
theorem computable_linY2_with {α : Type} {ea : α ↪ List Bool}
    {c κ mId j t : α → ℕ} {e : α → Bool}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (ht : ComputableInPolyTime t ea encUnary) (he : ComputableInPolyTime e ea encBool) :
    ComputableInPolyTime (fun x => linY2 (c x) (κ x) (mId x) (j x) (t x) (e x)) ea encSlotList :=
  slotListCons
    (computable_slotMaskR_with hc hκ hm hj
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (computable_mulCheckReps_unary hκ) ht)))
    (slotListOpt he (computable_slotR_with hc hκ hm))

/-- `linA2` is polynomial-time with binary `c, mId, j` and unary `κ, t`. -/
theorem computable_linA2_with {α : Type} {ea : α ↪ List Bool}
    {c κ mId j t : α → ℕ} {e : α → Bool}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (ht : ComputableInPolyTime t ea encUnary) (he : ComputableInPolyTime e ea encBool) :
    ComputableInPolyTime (fun x => linA2 (c x) (κ x) (mId x) (j x) (t x) (e x)) ea encSlotList :=
  slotListCons
    (computable_slotMaskU_with hc hκ hm hj
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (computable_mulCheckReps_unary hκ) ht) (.const 1))))
    (slotListOpt he (computable_slotMaskU_with hc hκ hm hj (.const 0)))

/-- `linB2` is polynomial-time with binary `c, mId, j` and unary `κ, t`. -/
theorem computable_linB2_with {α : Type} {ea : α ↪ List Bool}
    {c κ mId j t : α → ℕ} {e y : α → Bool}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (ht : ComputableInPolyTime t ea encUnary) (he : ComputableInPolyTime e ea encBool)
    (hy : ComputableInPolyTime y ea encBool) :
    ComputableInPolyTime (fun x => linB2 (c x) (κ x) (mId x) (j x) (t x) (e x) (y x))
      ea encSlotList :=
  slotListCons
    (computable_slotRecvV_with hc hκ hm hj
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (computable_mulCheckReps_unary hκ) ht) (.const 1))))
    (slotListAppend
      (slotListOpt he (computable_slotRecvV_with hc hκ hm hj (.const 0)))
      (slotListOpt hy (computable_slotChoiceC_with hc hκ hm hj)))

/-- `linD` is polynomial-time with binary `c, mId, idA` and unary `κ`. -/
theorem computable_linD_with {α : Type} {ea : α ↪ List Bool} {c κ mId idA : α → ℕ}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (ha : ComputableInPolyTime idA ea encNat) :
    ComputableInPolyTime (fun x => linD (c x) (κ x) (mId x) (idA x)) ea encSlotList :=
  slotListCons (computable_slotR_with hc hκ hm) (slotListCons ha (.const []))

/-- `linE` is polynomial-time with binary `c, mId, idB` and unary `κ`. -/
theorem computable_linE_with {α : Type} {ea : α ↪ List Bool} {c κ mId idB : α → ℕ}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hb : ComputableInPolyTime idB ea encNat) :
    ComputableInPolyTime (fun x => linE (c x) (κ x) (mId x) (idB x)) ea encSlotList :=
  let hf := ComputableInPolyTime.fst ea encNat
  let hs := ComputableInPolyTime.snd ea encNat
  slotListAppend
    (ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range_binary' (computable_mulCheckReps_unary hκ))
      (computable_slotChoiceC_with (hc.comp hf) (hκ.comp hf) (hm.comp hf) hs))
    (slotListCons hb (.const []))

/-- `linCheckU` is polynomial-time with binary `c, mId, idU` and unary `κ`. -/
theorem computable_linCheckU_with {α : Type} {ea : α ↪ List Bool}
    {c κ mId idU : α → ℕ} {e : α → Bool}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hu : ComputableInPolyTime idU ea encNat)
    (he : ComputableInPolyTime e ea encBool) :
    ComputableInPolyTime (fun x => linCheckU (c x) (κ x) (mId x) (idU x) (e x)) ea encSlotList :=
  let hf := ComputableInPolyTime.fst ea encNat
  let hs := ComputableInPolyTime.snd ea encNat
  slotListAppend
    (slotListAppend
      (ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range_binary' (computable_mulCheckReps_unary hκ))
        (computable_slotMaskU_with (hc.comp hf) (hκ.comp hf) (hm.comp hf) hs (.const 0)))
      (slotListOpt he (computable_slotR_with hc hκ hm)))
    (slotListCons hu (.const []))

/-- `linCheckV` is polynomial-time with binary `c, mId, idV` and unary `κ`. -/
theorem computable_linCheckV_with {α : Type} {ea : α ↪ List Bool}
    {c κ mId idV : α → ℕ} {d : α → Bool}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hv : ComputableInPolyTime idV ea encNat)
    (hd : ComputableInPolyTime d ea encBool) :
    ComputableInPolyTime (fun x => linCheckV (c x) (κ x) (mId x) (idV x) (d x)) ea encSlotList :=
  let hf := ComputableInPolyTime.fst ea encNat
  let hs := ComputableInPolyTime.snd ea encNat
  let hr := ComputableInPolyTime.range_binary' (computable_mulCheckReps_unary hκ)
  slotListAppend
    (slotListAppend
      (ComputableInPolyTime.mapWithInput hr
        (computable_slotRecvV_with (hc.comp hf) (hκ.comp hf) (hm.comp hf) hs (.const 0)))
      (slotListCond hd (ComputableInPolyTime.mapWithInput hr
        (computable_slotChoiceC_with (hc.comp hf) (hκ.comp hf) (hm.comp hf) hs))))
    (slotListCons hv (.const []))

/-! ### Boolean folds, `lookupMulReq`, and reply extractors -/

private theorem foldl_xor_range (f : ℕ → Bool) (k : ℕ) :
    ((List.range k).map f).foldl (· ^^ ·) false = xorRange f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih, xorRange]

private theorem foldl_and_range (f : ℕ → Bool) (k : ℕ) :
    ((List.range k).map f).foldl (· && ·) true = allNat f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih, allNat]

private theorem foldl_and_map_eq_all {β : Type} (l : List β) (f : β → Bool) (acc : Bool) :
    (l.map f).foldl (· && ·) acc = (acc && l.all f) := by
  induction l generalizing acc with
  | nil => cases acc <;> rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, List.all_cons, ih, Bool.and_assoc]

/-- `xorRange` over a unary count and binary-indexed predicate is polynomial-time. -/
theorem computable_xorRange_with {α : Type} {ea : α ↪ List Bool}
    {f : α → ℕ → Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k ea encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encProd ea encNat) encBool) :
    ComputableInPolyTime (fun a => xorRange (f a) (k a)) ea encBool :=
  (ComputableInPolyTime.bitsFoldlWithInput (· ^^ ·)
    (ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range_binary' hk) hf)
    (.const false)).of_enc_eq fun a => congrArg encBool (foldl_xor_range (f a) (k a)).symm

/-- `allNat` over a unary count and binary-indexed predicate is polynomial-time. -/
theorem computable_allNat_with {α : Type} {ea : α ↪ List Bool}
    {f : α → ℕ → Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k ea encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encProd ea encNat) encBool) :
    ComputableInPolyTime (fun a => allNat (f a) (k a)) ea encBool :=
  (ComputableInPolyTime.bitsFoldlWithInput (· && ·)
    (ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range_binary' hk) hf)
    (.const true)).of_enc_eq fun a => congrArg encBool (foldl_and_range (f a) (k a)).symm

/-- `List.all` on a framed `List ℕ` with a captured predicate is polynomial-time. -/
theorem computable_slotListAll_with {α : Type} {ea : α ↪ List Bool}
    {l : α → List ℕ} {f : α → ℕ → Bool}
    (hl : ComputableInPolyTime l ea encSlotList)
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encProd ea encNat) encBool) :
    ComputableInPolyTime (fun a => (l a).all (f a)) ea encBool :=
  (ComputableInPolyTime.bitsFoldlWithInput (· && ·)
    (ComputableInPolyTime.mapToBitsWithInput hl hf) (.const true)).of_enc_eq fun a => by
      simp only [foldl_and_map_eq_all, Bool.true_and]

/-- `p0XorUWord` is polynomial-time with binary `mId` and unary `K`. -/
theorem computable_p0XorUWord_with {α : Type} {ea : α ↪ List Bool}
    {p0 : α → MulP0WordState} {mId K : α → ℕ}
    (hp0 : ComputableInPolyTime p0 ea encMulP0WordState)
    (hm : ComputableInPolyTime mId ea encNat) (hK : ComputableInPolyTime K ea encUnary) :
    ComputableInPolyTime (fun a => p0XorUWord (p0 a) (mId a) (K a)) ea encBool := by
  refine computable_xorRange_with hK ?_
  have hl : ComputableInPolyTime (fun q : α × ℕ =>
      ((p0 q.1).otData.lookup (mId q.1, q.2)).getD ([], []))
      (encProd ea encNat) (encProd encBits encBits) := by realize_ppt
  have hbit := ComputableInPolyTime.bitsGetDWithInput (hl.snd') (.const 0) false
  refine hbit.of_enc_eq fun q => ?_
  cases (p0 q.1).otData.lookup (mId q.1, q.2) <;> rfl

/-- `p1XorCWord` is polynomial-time with binary `mId` and unary `K`. -/
theorem computable_p1XorCWord_with {α : Type} {ea : α ↪ List Bool}
    {p1 : α → MulP1WordState} {mId K : α → ℕ}
    (hp1 : ComputableInPolyTime p1 ea encMulP1WordState)
    (hm : ComputableInPolyTime mId ea encNat) (hK : ComputableInPolyTime K ea encUnary) :
    ComputableInPolyTime (fun a => p1XorCWord (p1 a) (mId a) (K a)) ea encBool :=
  computable_xorRange_with hK (by realize_ppt)

/-- `p1XorVWord` is polynomial-time with binary `mId` and unary `K`. -/
theorem computable_p1XorVWord_with {α : Type} {ea : α ↪ List Bool}
    {p1 : α → MulP1WordState} {mId K : α → ℕ}
    (hp1 : ComputableInPolyTime p1 ea encMulP1WordState)
    (hm : ComputableInPolyTime mId ea encNat) (hK : ComputableInPolyTime K ea encUnary) :
    ComputableInPolyTime (fun a => p1XorVWord (p1 a) (mId a) (K a)) ea encBool := by
  refine computable_xorRange_with hK ?_
  have hl : ComputableInPolyTime (fun q : α × ℕ =>
      ((p1 q.1).recvV.lookup (mId q.1, q.2)).getD [])
      (encProd ea encNat) encBits := by realize_ppt
  have hbit := ComputableInPolyTime.bitsGetDWithInput hl (.const 0) false
  refine hbit.of_enc_eq fun q => ?_
  cases (p1 q.1).recvV.lookup (mId q.1, q.2) <;> rfl

/-- `MulSpec.inBounds` is polynomial-time over binary `c` and `encMulSpec`. -/
theorem computable_inBounds_with {α : Type} {ea : α ↪ List Bool}
    {c : α → ℕ} {sp : α → MulSpec}
    (hc : ComputableInPolyTime c ea encNat) (hsp : ComputableInPolyTime sp ea encMulSpec) :
    ComputableInPolyTime (fun a => (sp a).inBounds (c a)) ea encBool := by
  have h : ComputableInPolyTime (fun a =>
      decide ((sp a).idA < c a) && decide ((sp a).idB < c a) &&
        decide ((sp a).idU < c a) && decide ((sp a).idV < c a) &&
        !((sp a).idU == (sp a).idA) && !((sp a).idV == (sp a).idB)) ea encBool := by
    realize_ppt
  refine h.of_enc_eq fun a => congrArg encBool ?_
  apply Bool.eq_iff_iff.mpr
  simp [MulSpec.inBounds, and_assoc]

/-- `lookupMulReq` is polynomial-time over binary `c, mId` and `encReqList`. -/
theorem computable_lookupMulReq_with {α : Type} {ea : α ↪ List Bool}
    {c : α → ℕ} {l : α → List (ℕ × MulSpec)} {mId : α → ℕ}
    (hc : ComputableInPolyTime c ea encNat) (hl : ComputableInPolyTime l ea encReqList)
    (hm : ComputableInPolyTime mId ea encNat) :
    ComputableInPolyTime (fun a => lookupMulReq (c a) (l a) (mId a)) ea encOptMulSpec := by
  have ho : ComputableInPolyTime (fun a => (l a).lookup (mId a)) ea encOptMulSpec :=
    ComputableInPolyTime.listLookup_with hl hm
  have hsp : ComputableInPolyTime (fun a => ((l a).lookup (mId a)).getD ⟨0, 0, 0, 0⟩)
      ea encMulSpec := by realize_ppt
  have hb := computable_inBounds_with hc hsp
  have hres : ComputableInPolyTime (fun a =>
      if ((l a).lookup (mId a)).isSome &&
          (((l a).lookup (mId a)).getD ⟨0, 0, 0, 0⟩).inBounds (c a) then
        some (((l a).lookup (mId a)).getD ⟨0, 0, 0, 0⟩)
      else none) ea encOptMulSpec := by realize_ppt
  refine hres.of_enc_eq fun a => ?_
  dsimp only [lookupMulReq]
  cases (l a).lookup (mId a) <;> rfl

/-- Extract the opened bit from `some (.openedLin _ b)`. -/
@[expose] def andOutOpenedBit : Option HComAndOutput → Option Bool
  | some (.openedLin _ b) => some b
  | _ => none

/-- Test whether an optional `HComAndOutput` is `some .aborted`. -/
@[expose] def andOutIsAborted : Option HComAndOutput → Bool
  | some .aborted => true
  | _ => false

/-- Extract the delivered bit string from `some (.delivered bs)`. -/
@[expose] def otOutDelivered : Option (OTOutput (List Bool)) → Option (List Bool)
  | some (.delivered bs) => some bs
  | _ => none

/-- Test whether an optional `OTOutput (List Bool)` is `some .aborted`. -/
@[expose] def otOutIsAborted : Option (OTOutput (List Bool)) → Bool
  | some .aborted => true
  | _ => false

/-- Tag of `CheckLoopRes`: `0 = waiting`, `1 = passed`, `2 = failed`. -/
@[expose] def checkResTag : CheckLoopRes → Fin 3
  | .waiting => 0
  | .passed _ => 1
  | .failed => 2

/-- Payload of `CheckLoopRes.passed`, defaulting to `[]`. -/
@[expose] def checkResYs : CheckLoopRes → List Bool
  | .passed ys => ys
  | _ => []

/-- `andOutOpenedBit` is polynomial-time. -/
@[fun_prop] theorem computable_andOutOpenedBit :
    ComputableInPolyTime andOutOpenedBit encOptAndOut encOptBool := by
  have h1 : ComputableInPolyTime (fun o : HComAndOutput => andOutOpenedBit (some o))
      encHComAndOutput encOptBool :=
    ((encHComAndOutput_elim_polyTime (encP := encUnit) (encE := encOptBool)
      (g0 := fun _ => none) (g1 := fun p => some p.2.2)
      (g2 := fun _ => none) (g3 := fun _ => none)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun o => by cases o <;> rfl
  have h2 : ComputableInPolyTime (fun o : Option HComAndOutput =>
      if o.isSome then andOutOpenedBit (some (o.getD .aborted)) else none)
      encOptAndOut encOptBool := by realize_ppt
  exact h2.of_enc_eq fun o => by cases o <;> rfl

/-- `andOutIsAborted` is polynomial-time. -/
@[fun_prop] theorem computable_andOutIsAborted :
    ComputableInPolyTime andOutIsAborted encOptAndOut encBool := by
  have h : ComputableInPolyTime (fun o : Option HComAndOutput => o == some .aborted)
      encOptAndOut encBool := by realize_ppt
  exact h.of_enc_eq fun o => by rcases o with _ | (_ | _ | _ | _) <;> simp [andOutIsAborted]

/-- `otOutDelivered` is polynomial-time. -/
@[fun_prop] theorem computable_otOutDelivered :
    ComputableInPolyTime otOutDelivered encOptOTOut encOptBits := by
  have hconv : ComputableInPolyTime (fun o : Option (OTOutput (List Bool)) =>
      o.map otOutputBitsEquiv) encOptOTOut (encSilentOption encOptBits) :=
    ComputableInPolyTime.of_eq fun o => by rcases o with _ | (_ | _) <;> rfl
  have hget : ComputableInPolyTime (fun o : Option (Option (List Bool)) => o.getD none)
      (encSilentOption encOptBits) encOptBits := by realize_ppt
  exact (hget.comp hconv).of_enc_eq fun o => by rcases o with _ | (_ | _) <;> rfl

/-- `otOutIsAborted` is polynomial-time. -/
@[fun_prop] theorem computable_otOutIsAborted :
    ComputableInPolyTime otOutIsAborted encOptOTOut encBool := by
  have h : ComputableInPolyTime (fun o : Option (OTOutput (List Bool)) => o == some .aborted)
      encOptOTOut encBool := by realize_ppt
  exact h.of_enc_eq fun o => by rcases o with _ | (_ | _) <;> simp [otOutIsAborted]

/-- `checkResTag` is polynomial-time. -/
@[fun_prop] theorem computable_checkResTag :
    ComputableInPolyTime checkResTag encCheckLoopRes encFin3 :=
  ((encCheckLoopRes_elim_polyTime (encP := encUnit) (encE := encFin3)
    (g0 := fun _ => 0) (g1 := fun _ => 1) (g2 := fun _ => 2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun r => by cases r <;> rfl

/-- `checkResYs` is polynomial-time. -/
@[fun_prop] theorem computable_checkResYs :
    ComputableInPolyTime checkResYs encCheckLoopRes encBits :=
  ((encCheckLoopRes_elim_polyTime (encP := encUnit) (encE := encBits)
    (g0 := fun _ => []) (g1 := fun p => p.2) (g2 := fun _ => [])
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun r => by cases r <;> rfl

/-- `OTInput.send` is polynomial-time into `encOTBitsInput`. -/
@[fun_prop] theorem computable_otInput_send :
    ComputableInPolyTime (OTInput.send (M := List Bool)) encOTBitsMsgs encOTBitsInput := by
  have h : ComputableInPolyTime (fun m : OTMessages (List Bool) =>
      (Sum.inl m : OTMessages (List Bool) ⊕ Option Bool))
      encOTBitsMsgs (encSum encOTBitsMsgs encOptBool) := by realize_ppt
  exact h.of_enc_eq fun _ => rfl

/-- `OTInput.choose` is polynomial-time into `encOTBitsInput`. -/
@[fun_prop] theorem computable_otInput_choose :
    ComputableInPolyTime (OTInput.choose (M := List Bool)) encBool encOTBitsInput :=
  ComputableInPolyTime.of_finite _

/-! ### Oracle-PPT combinators over `mulPartyIface` -/

/-- Pure polynomial-time return lowered over `mulPartyIface`. -/
theorem mulOppt_pure {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim : α → ℕ} {f : α → β} (hf : ComputableInPolyTime f ea eb) :
    IsOraclePPTOn ea eb fun a => mulLow (lim a) (pure (f a)) :=
  (hf.isOraclePPTOn (Operation := Fin 2)).congr fun _ _ _ _ => by
    rw [mulLow, ProbOracleComp.lowerWith_pure]
    rfl

/-- Monadic bind lowered over `mulPartyIface`, keeping the caller input. -/
theorem mulOppt_bind {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ec : γ ↪ List Bool} {lim : α → ℕ}
    {p : α → ProbOracleComp MulPartySpec β} {k : α × β → ProbOracleComp MulPartySpec γ}
    (hp : IsOraclePPTOn ea eb fun a => mulLow (lim a) (p a))
    (hk : IsOraclePPTOn (encProd ea eb) ec fun z => mulLow (lim z.1) (k z)) :
    IsOraclePPTOn ea ec fun a => mulLow (lim a) (p a >>= fun b => k (a, b)) :=
  (hp.bind_with (second := fun a b => mulLow (lim a) (k (a, b))) hk).congr fun _ _ _ _ => by
    dsimp only [mulLow]
    rw [ProbOracleComp.lowerWith_bind]
    rfl

/-- Sequencing lowered over `mulPartyIface` when the first result is discarded. -/
theorem mulOppt_seq {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ec : γ ↪ List Bool} {lim : α → ℕ}
    {p : α → ProbOracleComp MulPartySpec β} {k : α → ProbOracleComp MulPartySpec γ}
    (hp : IsOraclePPTOn ea eb fun a => mulLow (lim a) (p a))
    (hk : IsOraclePPTOn ea ec fun a => mulLow (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a => mulLow (lim a) (p a >>= fun _ => k a) :=
  mulOppt_bind hp (hk.preprocess (ComputableInPolyTime.fst ea eb))

/-- Boolean conditional lowered over `mulPartyIface`. -/
theorem mulOppt_cond {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim : α → ℕ} {cond : α → Bool} {yes no : α → ProbOracleComp MulPartySpec β}
    (hc : ComputableInPolyTime cond ea encBool)
    (hy : IsOraclePPTOn ea eb fun a => mulLow (lim a) (yes a))
    (hn : IsOraclePPTOn ea eb fun a => mulLow (lim a) (no a)) :
    IsOraclePPTOn ea eb fun a => mulLow (lim a) (if cond a then yes a else no a) :=
  (IsOraclePPTOn.cond hc hy hn).congr fun a _ _ _ => by cases cond a <;> rfl

/-- Sampling `unifBool` lowered over `mulPartyIface`. -/
theorem mulOppt_sample_unifBool {α : Type} {ea : α ↪ List Bool} {lim : α → ℕ} :
    IsOraclePPTOn ea encBool fun a => mulLow (lim a) (ProbOracleComp.sample unifBool) := by
  have hp : IsPPTOn ea encBool (fun _ => unifBool) :=
    (isPPTOn_uniform_bool ea).congr fun _ => by rw [ProbComp.eval_uniform, eval_unifBool]
  exact (hp.isOraclePPTOn (Operation := Fin 2)).congr fun _ _ _ _ => by
    rw [mulLow, ProbOracleComp.lowerWith_sample]
    rfl

/-- Sampling `uniformBits (k a)` lowered over `mulPartyIface` for unary `k`. -/
theorem mulOppt_sample_uniformBits {α : Type} {ea : α ↪ List Bool}
    {lim k : α → ℕ} (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encBits fun a =>
      mulLow (lim a) (ProbOracleComp.sample (uniformBits (k a))) := by
  have hp : IsPPTOn ea encBits (fun a => uniformBits (k a)) :=
    ((isPPTOn_uniform_bool ea).replicate_bool hk).congr fun a => by
      rw [ProbComp.eval_replicate, ProbComp.eval_uniform, Probability.PMF.pi_uniformOfFintype,
        BitString.eval_uniformBits, BitString.uniformList]
  exact (hp.isOraclePPTOn (Operation := Fin 2)).congr fun _ _ _ _ => by
    rw [mulLow, ProbOracleComp.lowerWith_sample]
    rfl

private theorem mulLow_query (lim : ℕ) (c : HetSubSessionCall 2 2 HComMulSubIn) :
    mulLow lim (ProbOracleComp.query (spec := MulPartySpec) c) =
      mulPartyIface.lowerQuery lim c :=
  ProbOracleComp.simulate_query (mulPartyIface.lowerQuery lim) c

/-- Single `qHComAnd` query lowered over `mulPartyIface`. -/
theorem mulOppt_qHComAnd {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {party : α → Fin 2} {x : α → HComAndInput}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hparty : ComputableInPolyTime party ea encFin2)
    (hx : ComputableInPolyTime x ea encHComAndInput) :
    IsOraclePPTOn ea encOptAndOut fun a => mulLow (lim a) (qHComAnd (party a) (x a)) := by
  have hq : ComputableInPolyTime (fun a => (party a, x a)) ea hcomAndPartyPort.query :=
    hparty.prod hx
  exact ((IsOraclePPTOn.query_take (0 : Fin 2) hq.encoding_comp hlim).map
    hcomAndPartyPort.replyDecoder.computableInPolyTime).congr fun a _ _ _ => by
      change ProbOracleComp.runWith _ _ _ =
        ProbOracleComp.runWith _
          (mulLow (lim a) (ProbOracleComp.query (spec := MulPartySpec) ⟨0, party a, x a⟩)) _
      rw [mulLow_query]
      rfl

/-- Single `qOT` query lowered over `mulPartyIface`. -/
theorem mulOppt_qOT {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} (party : Fin 2) {sid : α → MulOTSID} {x : α → OTInput (List Bool)}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hsid : ComputableInPolyTime sid ea encMulOTSID)
    (hx : ComputableInPolyTime x ea encOTBitsInput) :
    IsOraclePPTOn ea encOptOTOut fun a => mulLow (lim a) (qOT party (sid a) (x a)) := by
  have hsub : ComputableInPolyTime (fun a => (⟨sid a, x a⟩ : SubSessionInput MulOTSID _))
      ea (encSubSessionInput MulOTSID (OTInput (List Bool)) encMulOTSID encOTBitsInput) := by
    realize_ppt
  have hq : ComputableInPolyTime (fun a => (party, (⟨sid a, x a⟩ : SubSessionInput MulOTSID _)))
      ea mulOTPartyPort.query :=
    (ComputableInPolyTime.const party).prod hsub
  exact ((IsOraclePPTOn.query_take (1 : Fin 2) hq.encoding_comp hlim).map
    mulOTPartyPort.replyDecoder.computableInPolyTime).congr fun a _ _ _ => by
      change ProbOracleComp.runWith _ _ _ =
        ProbOracleComp.runWith _
          (mulLow (lim a) (ProbOracleComp.query (spec := MulPartySpec) ⟨1, party, ⟨sid a, x a⟩⟩)) _
      rw [mulLow_query]
      rfl

/-! ### Generic bounded-growth `ℕ`-loop rule and the six `HComMulProtocol` loops -/

private theorem iterate_natLoop_eq {Acc : Type} (lim : ℕ) (init : Acc)
    (step : ℕ → Acc → ProbOracleComp MulPartySpec Acc)
    (loop : ℕ → ProbOracleComp MulPartySpec Acc)
    (h0 : loop 0 = pure init) (hsucc : ∀ t, loop (t + 1) = loop t >>= step t) :
    ∀ k, OracleComp.iterate k
        (fun st : ℕ × Acc => (fun v => (st.1 + 1, v)) <$> mulLow lim (step st.1 st.2)) (0, init) =
      (fun v => (k, v)) <$> mulLow lim (loop k)
  | 0 => by
    simp only [OracleComp.iterate_zero, h0, mulLow, ProbOracleComp.lowerWith_pure]
    rfl
  | k + 1 => by
    rw [OracleComp.iterate_succ, iterate_natLoop_eq lim init step loop h0 hsucc k, hsucc]
    dsimp only [mulLow]
    rw [ProbOracleComp.lowerWith_bind]
    exact (bind_map_left (fun v => (k, v)) _ _).trans
      (map_bind (fun v => (k + 1, v))
        (ProbOracleComp.lowerWith mulPartyIface lim (loop k))
        (fun a => ProbOracleComp.lowerWith mulPartyIface lim (step k a))).symm

private theorem mulOppt_natLoop {α Acc : Type} {ea : α ↪ List Bool} {eAcc : Acc ↪ List Bool}
    {lim count : α → ℕ} (init : Acc)
    (step : α → ℕ → Acc → ProbOracleComp MulPartySpec Acc)
    (loop : α → ℕ → ProbOracleComp MulPartySpec Acc)
    (h0 : ∀ a, loop a 0 = pure init)
    (hsucc : ∀ a t, loop a (t + 1) = loop a t >>= step a t)
    (hcount : ComputableInPolyTime count ea encUnary)
    (hstep : IsOraclePPTOn (encProd ea (encProd encUnary eAcc)) eAcc
      fun p => mulLow (lim p.1) (step p.1 p.2.1 p.2.2))
    (g : ℕ)
    (hgrow : ∀ a t acc v, v ∈ OracleComp.support (mulLow (lim a) (step a t acc)) →
      (eAcc v).length ≤ (eAcc acc).length + g) :
    IsOraclePPTOn ea eAcc fun a => mulLow (lim a) (loop a (count a)) := by
  let eSt := encProd encUnary eAcc
  have hstep' : IsOraclePPTOn (encProd ea eSt) eSt fun p =>
      (fun v => (p.2.1 + 1, v)) <$> mulLow (lim p.1) (step p.1 p.2.1 p.2.2) := by
    refine hstep.map_with ?_
    have ht : ComputableInPolyTime (fun z : (α × (ℕ × Acc)) × Acc => let p := z.1; p.2.1 + 1)
        (encProd (encProd ea eSt) eAcc) encUnary :=
      ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.fst encUnary eAcc).comp
          ((ComputableInPolyTime.snd ea eSt).comp (ComputableInPolyTime.fst _ _))) (.const 1)
    exact ht.prod (ComputableInPolyTime.snd _ _)
  have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
    (initial := fun _ : α => ((0 : ℕ), init)) (count := count)
    (step := fun a st => (fun v => (st.1 + 1, v)) <$> mulLow (lim a) (step a st.1 st.2))
    hcount (.const (0, init)) hstep' (growth := fun _ => g + 2) (.const (g + 2))
    (fun a ⟨t, acc⟩ next hnext => by
      obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      have hvg := hgrow a t acc v hv
      change (encProd encUnary eAcc (t + 1, v)).length ≤
        (encProd encUnary eAcc (t, acc)).length + (g + 2)
      enc_len [hvg])
  refine (hiter.map (ComputableInPolyTime.snd encUnary eAcc)).congr fun a _ _ _ => ?_
  rw [iterate_natLoop_eq (lim a) init (step a) (loop a) (h0 a) (hsucc a) (count a),
    Functor.map_map]
  simp only [id_map']

private theorem length_encCheckLoopRes_passed (ys : List Bool) :
    (encCheckLoopRes (.passed ys)).length = ys.length + 2 := by
  rw [encCheckLoopRes_apply]
  enc_len [encCheckLoopRes_toSum]

private theorem length_encCheckLoopRes_waiting :
    (encCheckLoopRes .waiting).length = 1 := by decide

private theorem length_encCheckLoopRes_failed :
    (encCheckLoopRes .failed).length = 2 := by decide

/-- `commitListLoop` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem mulOppt_commitListLoop {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} (party : Fin 2) {slotFn : α → ℕ → ℕ} {bs : α → List Bool} {k : α → ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hslot : ∀ {β : Type} {eb : β ↪ List Bool} {f : β → α} {t : β → ℕ},
      ComputableInPolyTime f eb ea → ComputableInPolyTime t eb encUnary →
      ComputableInPolyTime (fun b => slotFn (f b) (t b)) eb encNat)
    (hbs : ComputableInPolyTime bs ea encBits)
    (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encUnit fun a =>
      mulLow (lim a) (commitListLoop party (slotFn a) (bs a) (k a)) := by
  let ha := ComputableInPolyTime.fst ea (encProd encUnary encUnit)
  let ht := (ComputableInPolyTime.fst encUnary encUnit).comp
    (ComputableInPolyTime.snd ea (encProd encUnary encUnit))
  have hs := hslot ha ht
  have hb := ComputableInPolyTime.bitsGetDWithInput (hbs.comp ha) ht false
  have hq : ComputableInPolyTime (fun p : α × (ℕ × Unit) =>
      HComAndInput.commit (slotFn p.1 p.2.1) ((bs p.1).getD p.2.1 false))
      (encProd ea (encProd encUnary encUnit)) encHComAndInput := by realize_ppt
  exact mulOppt_natLoop ()
    (fun a t _ => qHComAnd party (.commit (slotFn a t) ((bs a).getD t false)) >>= fun _ => pure ())
    (fun a => commitListLoop party (slotFn a) (bs a))
    (fun _ => rfl) (fun _ _ => rfl) hk
    (mulOppt_seq (mulOppt_qHComAnd (hlim.comp ha) (.const party) hq) (mulOppt_pure (.const ())))
    0 (fun _ _ ⟨⟩ ⟨⟩ _ => Nat.le_refl _)

/-- `pollCommitsLoop` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem mulOppt_pollCommitsLoop {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} (party : Fin 2) {slotFn : α → ℕ → ℕ} {k : α → ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hslot : ∀ {β : Type} {eb : β ↪ List Bool} {f : β → α} {t : β → ℕ},
      ComputableInPolyTime f eb ea → ComputableInPolyTime t eb encUnary →
      ComputableInPolyTime (fun b => slotFn (f b) (t b)) eb encNat)
    (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encBool fun a =>
      mulLow (lim a) (pollCommitsLoop party (slotFn a) (k a)) := by
  let eP := encProd ea (encProd encUnary encBool)
  let ha : ComputableInPolyTime Prod.fst eP ea := .fst _ _
  let ht : ComputableInPolyTime (fun p : α × (ℕ × Bool) => p.2.1) eP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  let hok : ComputableInPolyTime (fun p : α × (ℕ × Bool) => p.2.2) eP encBool :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  have hs := hslot ha ht
  have hq : ComputableInPolyTime (fun p : α × (ℕ × Bool) =>
      HComAndInput.queryCommit (slotFn p.1 p.2.1)) eP encHComAndInput := by realize_ppt
  have hpost : ComputableInPolyTime (fun z : (α × (ℕ × Bool)) × Option HComAndOutput =>
      let p := z.1
      z.2 == some (.committed (slotFn p.1 p.2.1))) (encProd eP encOptAndOut) encBool := by
    have hs' := hs.comp (ComputableInPolyTime.fst eP encOptAndOut)
    realize_ppt
  exact mulOppt_natLoop true
    (fun a t ok =>
      if !ok then pure false
      else qHComAnd party (.queryCommit (slotFn a t)) >>= fun out =>
        pure (out == some (.committed (slotFn a t))))
    (fun a => pollCommitsLoop party (slotFn a))
    (fun _ => rfl) (fun _ _ => rfl) hk
    (mulOppt_cond (by realize_ppt) (mulOppt_pure (.const false))
      (mulOppt_bind (mulOppt_qHComAnd (hlim.comp ha) (.const party) hq) (mulOppt_pure hpost)))
    0 (fun _ _ acc v _ => by cases acc <;> cases v <;> decide)

/-- `openCheckPairLoop` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem mulOppt_openCheckPairLoop {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {linY linA : α → ℕ → Bool → List ℕ} {es : α → List Bool} {k : α → ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hY : ∀ {β : Type} {eb : β ↪ List Bool} {f : β → α} {t : β → ℕ} {e : β → Bool},
      ComputableInPolyTime f eb ea → ComputableInPolyTime t eb encUnary →
      ComputableInPolyTime e eb encBool →
      ComputableInPolyTime (fun b => linY (f b) (t b) (e b)) eb encSlotList)
    (hA : ∀ {β : Type} {eb : β ↪ List Bool} {f : β → α} {t : β → ℕ} {e : β → Bool},
      ComputableInPolyTime f eb ea → ComputableInPolyTime t eb encUnary →
      ComputableInPolyTime e eb encBool →
      ComputableInPolyTime (fun b => linA (f b) (t b) (e b)) eb encSlotList)
    (hes : ComputableInPolyTime es ea encBits)
    (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encUnit fun a =>
      mulLow (lim a) (openCheckPairLoop (linY a) (linA a) (es a) (k a)) := by
  let eP := encProd ea (encProd encUnary encUnit)
  let ha : ComputableInPolyTime Prod.fst eP ea := .fst _ _
  let ht : ComputableInPolyTime (fun p : α × (ℕ × Unit) => p.2.1) eP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have he := ComputableInPolyTime.bitsGetDWithInput (hes.comp ha) ht false
  have hy := hY ha ht he
  have hA' := hA ha ht he
  have hqY : ComputableInPolyTime (fun p : α × (ℕ × Unit) =>
      HComAndInput.openLin (linY p.1 p.2.1 ((es p.1).getD p.2.1 false))) eP encHComAndInput := by
    realize_ppt
  have hqA : ComputableInPolyTime (fun p : α × (ℕ × Unit) =>
      HComAndInput.openLin (linA p.1 p.2.1 ((es p.1).getD p.2.1 false))) eP encHComAndInput := by
    realize_ppt
  exact mulOppt_natLoop ()
    (fun a t _ => do
      let e := (es a).getD t false
      let _ ← qHComAnd 0 (.openLin (linY a t e))
      let _ ← qHComAnd 0 (.openLin (linA a t e))
      pure ())
    (fun a => openCheckPairLoop (linY a) (linA a) (es a))
    (fun _ => rfl) (fun _ _ => rfl) hk
    (mulOppt_seq (mulOppt_qHComAnd (hlim.comp ha) (.const 0) hqY)
      (mulOppt_seq (mulOppt_qHComAnd (hlim.comp ha) (.const 0) hqA) (mulOppt_pure (.const ()))))
    0 (fun _ _ ⟨⟩ ⟨⟩ _ => Nat.le_refl _)

private def checkRecvCombine (ys : List Bool) (e vt v0 ch : Bool)
    (oy oa : Option HComAndOutput) : CheckLoopRes :=
  if (andOutOpenedBit oy).isSome && (andOutOpenedBit oa).isSome then
    let y := (andOutOpenedBit oy).getD false
    let a := (andOutOpenedBit oa).getD false
    if a == ((vt ^^ (e && v0)) ^^ (y && ch)) then .passed (ys ++ [y]) else .failed
  else if andOutIsAborted oy || andOutIsAborted oa then .failed
  else .waiting

private theorem checkRecvCombine_eq (ys : List Bool) (e vt v0 ch : Bool)
    (oy oa : Option HComAndOutput) :
    checkRecvCombine ys e vt v0 ch oy oa =
      match oy, oa with
      | some (.openedLin _ y), some (.openedLin _ a) =>
        if a == ((vt ^^ (e && v0)) ^^ (y && ch)) then .passed (ys ++ [y]) else .failed
      | some .aborted, _ | _, some .aborted => .failed
      | _, _ => .waiting := by
  rcases oy with _ | (_ | _ | _ | _) <;> rcases oa with _ | (_ | _ | _ | _) <;> rfl

private theorem length_checkRecvCombine_le (ys : List Bool) (e vt v0 ch : Bool)
    (oy oa : Option HComAndOutput) :
    (encCheckLoopRes (checkRecvCombine ys e vt v0 ch oy oa)).length ≤
      (encCheckLoopRes (.passed ys)).length + 2 := by
  dsimp only [checkRecvCombine]
  split_ifs <;>
    simp only [length_encCheckLoopRes_passed, length_encCheckLoopRes_failed,
      length_encCheckLoopRes_waiting, List.length_append, List.length_singleton] <;>
    omega

private theorem computable_checkRecvCombine_with {β : Type} {eb : β ↪ List Bool}
    {ys : β → List Bool} {e vt v0 ch : β → Bool} {oy oa : β → Option HComAndOutput}
    (hys : ComputableInPolyTime ys eb encBits) (he : ComputableInPolyTime e eb encBool)
    (hvt : ComputableInPolyTime vt eb encBool) (hv0 : ComputableInPolyTime v0 eb encBool)
    (hch : ComputableInPolyTime ch eb encBool)
    (hoy : ComputableInPolyTime oy eb encOptAndOut)
    (hoa : ComputableInPolyTime oa eb encOptAndOut) :
    ComputableInPolyTime (fun b =>
      checkRecvCombine (ys b) (e b) (vt b) (v0 b) (ch b) (oy b) (oa b)) eb encCheckLoopRes := by
  have hyb : ComputableInPolyTime (fun b => (andOutOpenedBit (oy b)).getD false) eb encBool := by
    realize_ppt
  have hsing : ComputableInPolyTime (fun b => [(andOutOpenedBit (oy b)).getD false]) eb encBits :=
    (ComputableInPolyTime.of_finite (fun x : Bool => [x])).comp hyb
  have happ := ComputableInPolyTime.bitsAppend hys hsing
  realize_ppt [checkRecvCombine]

private def checkRecvStep (linY linA : ℕ → Bool → List ℕ) (vShift : ℕ)
    (es vs : List Bool) (ch : Bool) (t : ℕ) (prev : CheckLoopRes) :
    ProbOracleComp MulPartySpec CheckLoopRes :=
  match prev with
  | .waiting => pure .waiting
  | .failed => pure .failed
  | .passed ys => do
    let e := es.getD t false
    let oy ← qHComAnd 1 (.queryOpen (linY t e))
    let oa ← qHComAnd 1 (.queryOpen (linA t e))
    pure (checkRecvCombine ys e (vs.getD (vShift + t + 1) false) (vs.getD 0 false) ch oy oa)

private theorem checkRecvLoop_succ (linY linA : ℕ → Bool → List ℕ) (vShift : ℕ)
    (es vs : List Bool) (ch : Bool) (t : ℕ) :
    checkRecvLoop linY linA vShift es vs ch (t + 1) =
      checkRecvLoop linY linA vShift es vs ch t >>= checkRecvStep linY linA vShift es vs ch t := by
  dsimp only [checkRecvLoop, checkRecvStep]
  congr 1
  funext prev
  cases prev with
  | waiting | failed => rfl
  | passed ys =>
    dsimp only [checkRecvStep]
    congr 1
    funext oy
    congr 1
    funext oa
    rw [checkRecvCombine_eq]
    rcases oy with _ | (_ | _ | _ | _) <;> rcases oa with _ | (_ | _ | _ | _) <;> dsimp only
    split_ifs <;> rfl

private theorem checkRecvStep_grow (lim : ℕ) (linY linA : ℕ → Bool → List ℕ) (vShift : ℕ)
    (es vs : List Bool) (ch : Bool) (t : ℕ) (prev v : CheckLoopRes)
    (hv : v ∈ OracleComp.support (mulLow lim (checkRecvStep linY linA vShift es vs ch t prev))) :
    (encCheckLoopRes v).length ≤ (encCheckLoopRes prev).length + 2 := by
  cases prev with
  | waiting | failed =>
    simp only [checkRecvStep, mulLow, ProbOracleComp.lowerWith_pure] at hv
    rw [OracleComp.eq_of_mem_supportWith_pure hv]
    omega
  | passed ys =>
    simp only [checkRecvStep, mulLow, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_pure] at hv
    obtain ⟨oy, _, hv1⟩ := OracleComp.mem_supportWith_bind_iff.mp hv
    obtain ⟨oa, _, hv2⟩ := OracleComp.mem_supportWith_bind_iff.mp hv1
    rw [OracleComp.eq_of_mem_supportWith_pure hv2]
    exact length_checkRecvCombine_le ys _ _ _ ch oy oa

/-- `checkRecvLoop` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem mulOppt_checkRecvLoop {α : Type} {ea : α ↪ List Bool}
    {lim vShift k : α → ℕ} {linY linA : α → ℕ → Bool → List ℕ}
    {es vs : α → List Bool} {ch : α → Bool}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hY : ∀ {β : Type} {eb : β ↪ List Bool} {f : β → α} {t : β → ℕ} {e : β → Bool},
      ComputableInPolyTime f eb ea → ComputableInPolyTime t eb encUnary →
      ComputableInPolyTime e eb encBool →
      ComputableInPolyTime (fun b => linY (f b) (t b) (e b)) eb encSlotList)
    (hA : ∀ {β : Type} {eb : β ↪ List Bool} {f : β → α} {t : β → ℕ} {e : β → Bool},
      ComputableInPolyTime f eb ea → ComputableInPolyTime t eb encUnary →
      ComputableInPolyTime e eb encBool →
      ComputableInPolyTime (fun b => linA (f b) (t b) (e b)) eb encSlotList)
    (hsh : ComputableInPolyTime vShift ea encUnary)
    (hes : ComputableInPolyTime es ea encBits) (hvs : ComputableInPolyTime vs ea encBits)
    (hch : ComputableInPolyTime ch ea encBool) (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encCheckLoopRes fun a =>
      mulLow (lim a) (checkRecvLoop (linY a) (linA a) (vShift a) (es a) (vs a) (ch a) (k a)) := by
  let eP := encProd ea (encProd encUnary encCheckLoopRes)
  let ha : ComputableInPolyTime Prod.fst eP ea := .fst _ _
  let ht : ComputableInPolyTime (fun p : α × (ℕ × CheckLoopRes) => p.2.1) eP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  let hpr : ComputableInPolyTime (fun p : α × (ℕ × CheckLoopRes) => p.2.2) eP encCheckLoopRes :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  have he := ComputableInPolyTime.bitsGetDWithInput (hes.comp ha) ht false
  have hidx := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (hsh.comp ha) ht) (.const 1)
  have hvt := ComputableInPolyTime.bitsGetDWithInput (hvs.comp ha) hidx false
  have hv0 := ComputableInPolyTime.bitsGetDWithInput (hvs.comp ha) (.const 0) false
  have hys := computable_checkResYs.comp hpr
  have hqY : ComputableInPolyTime _ eP encHComAndInput :=
    (by have := hY ha ht he; realize_ppt : ComputableInPolyTime (fun p : α × (ℕ × CheckLoopRes) =>
      HComAndInput.queryOpen (linY p.1 p.2.1 ((es p.1).getD p.2.1 false))) eP encHComAndInput)
  have hqA : ComputableInPolyTime _ eP encHComAndInput :=
    (by have := hA ha ht he; realize_ppt : ComputableInPolyTime (fun p : α × (ℕ × CheckLoopRes) =>
      HComAndInput.queryOpen (linA p.1 p.2.1 ((es p.1).getD p.2.1 false))) eP encHComAndInput)
  let f1 := ComputableInPolyTime.fst eP encOptAndOut
  let f2 := ComputableInPolyTime.fst (encProd eP encOptAndOut) encOptAndOut
  let fp := f1.comp f2
  have hcomb := computable_checkRecvCombine_with (hys.comp fp) (he.comp fp) (hvt.comp fp)
    (hv0.comp fp) ((hch.comp ha).comp fp) ((ComputableInPolyTime.snd eP encOptAndOut).comp f2)
    (ComputableInPolyTime.snd _ _)
  have hbody := mulOppt_bind (mulOppt_qHComAnd (hlim.comp ha) (.const 1) hqY)
    (mulOppt_bind (mulOppt_qHComAnd ((hlim.comp ha).comp f1) (.const 1) (hqA.comp f1))
      (mulOppt_pure hcomb))
  have hstep : IsOraclePPTOn eP encCheckLoopRes fun p =>
      mulLow (lim p.1)
        (checkRecvStep (linY p.1) (linA p.1) (vShift p.1) (es p.1) (vs p.1) (ch p.1)
          p.2.1 p.2.2) :=
    (mulOppt_cond (cond := fun p : α × (ℕ × CheckLoopRes) => checkResTag p.2.2 == 1)
      (by realize_ppt) hbody (mulOppt_pure hpr)).congr fun ⟨_, _, prev⟩ _ _ _ => by
        cases prev <;> rfl
  exact mulOppt_natLoop (.passed [])
    (fun a => checkRecvStep (linY a) (linA a) (vShift a) (es a) (vs a) (ch a))
    (fun a => checkRecvLoop (linY a) (linA a) (vShift a) (es a) (vs a) (ch a))
    (fun _ => rfl) (fun a => checkRecvLoop_succ _ _ _ _ _ _) hk hstep 2
    (fun a => checkRecvStep_grow (lim a) _ _ _ _ _ _)

/-- `openB2Loop` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem mulOppt_openB2Loop {α : Type} {ea : α ↪ List Bool}
    {lim c κ mId j k : α → ℕ} {es ys : α → List Bool}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (hes : ComputableInPolyTime es ea encBits) (hys : ComputableInPolyTime ys ea encBits)
    (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encUnit fun a =>
      mulLow (lim a) (openB2Loop (c a) (κ a) (mId a) (j a) (es a) (ys a) (k a)) := by
  let eP := encProd ea (encProd encUnary encUnit)
  let ha : ComputableInPolyTime Prod.fst eP ea := .fst _ _
  let ht : ComputableInPolyTime (fun p : α × (ℕ × Unit) => p.2.1) eP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have he := ComputableInPolyTime.bitsGetDWithInput (hes.comp ha) ht false
  have hy := ComputableInPolyTime.bitsGetDWithInput (hys.comp ha) ht false
  have hlin := computable_linB2_with (hc.comp ha) (hκ.comp ha) (hm.comp ha) (hj.comp ha) ht he hy
  have hq : ComputableInPolyTime (fun p : α × (ℕ × Unit) =>
      HComAndInput.openLin (linB2 (c p.1) (κ p.1) (mId p.1) (j p.1) p.2.1
        ((es p.1).getD p.2.1 false) ((ys p.1).getD p.2.1 false))) eP encHComAndInput := by
    realize_ppt
  exact mulOppt_natLoop ()
    (fun a t _ => qHComAnd 1 (.openLin (linB2 (c a) (κ a) (mId a) (j a) t
      ((es a).getD t false) ((ys a).getD t false))) >>= fun _ => pure ())
    (fun a => openB2Loop (c a) (κ a) (mId a) (j a) (es a) (ys a))
    (fun _ => rfl) (fun _ _ => rfl) hk
    (mulOppt_seq (mulOppt_qHComAnd (hlim.comp ha) (.const 1) hq) (mulOppt_pure (.const ())))
    0 (fun _ _ ⟨⟩ ⟨⟩ _ => Nat.le_refl _)

private def verifyB2Combine (a : Bool) (ob : Option HComAndOutput) : CheckLoopRes :=
  if (andOutOpenedBit ob).isSome then
    if (andOutOpenedBit ob).getD false == a then .passed [] else .failed
  else if andOutIsAborted ob then .failed
  else .waiting

private theorem computable_verifyB2Combine :
    ComputableInPolyTime (fun q : Bool × Option HComAndOutput => verifyB2Combine q.1 q.2)
      (encProd encBool encOptAndOut) encCheckLoopRes := by
  dsimp only [verifyB2Combine]
  realize_ppt

private def verifyB2Step (c κ mId j : ℕ) (R : Bool) (rMasks uMasks es : List Bool)
    (t : ℕ) (prev : CheckLoopRes) : ProbOracleComp MulPartySpec CheckLoopRes :=
  match prev with
  | .waiting => pure .waiting
  | .failed => pure .failed
  | .passed _ => do
    let K := mulCheckReps κ
    let e := es.getD t false
    let y := rMasks.getD (K + t) false ^^ (e && R)
    let a := uMasks.getD (K + t + 1) false ^^ (e && uMasks.getD 0 false)
    let ob ← qHComAnd 0 (.queryOpen (linB2 c κ mId j t e y))
    pure (verifyB2Combine a ob)

private theorem verifyB2Loop_succ (c κ mId j : ℕ) (R : Bool) (rMasks uMasks es : List Bool)
    (t : ℕ) :
    verifyB2Loop c κ mId j R rMasks uMasks es (t + 1) =
      verifyB2Loop c κ mId j R rMasks uMasks es t >>=
        verifyB2Step c κ mId j R rMasks uMasks es t := by
  dsimp only [verifyB2Loop, verifyB2Step]
  congr 1
  funext prev
  cases prev with
  | waiting | failed => rfl
  | passed _ =>
    dsimp only [verifyB2Step]
    congr 1
    funext ob
    cases ob with
    | none => rfl
    | some o =>
      cases o with
      | openedLin _ b =>
        simp only [verifyB2Combine, andOutOpenedBit, Option.isSome_some, Option.getD_some,
          ↓reduceIte]
        cases b <;> cases uMasks.getD (mulCheckReps κ + t + 1) false <;>
          cases es.getD t false <;> cases uMasks.getD 0 false <;> rfl
      | _ => rfl

private theorem verifyB2Step_grow (lim c κ mId j : ℕ) (R : Bool) (rMasks uMasks es : List Bool)
    (t : ℕ) (prev v : CheckLoopRes)
    (hv : v ∈ OracleComp.support (mulLow lim (verifyB2Step c κ mId j R rMasks uMasks es t prev))) :
    (encCheckLoopRes v).length ≤ (encCheckLoopRes prev).length + 2 := by
  cases prev with
  | waiting | failed =>
    simp only [verifyB2Step, mulLow, ProbOracleComp.lowerWith_pure] at hv
    rw [OracleComp.eq_of_mem_supportWith_pure hv]
    omega
  | passed _ =>
    simp only [verifyB2Step, mulLow, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_pure] at hv
    obtain ⟨ob, _, hv1⟩ := OracleComp.mem_supportWith_bind_iff.mp hv
    rw [OracleComp.eq_of_mem_supportWith_pure hv1]
    dsimp only [verifyB2Combine]
    split_ifs <;>
      simp only [length_encCheckLoopRes_passed, length_encCheckLoopRes_failed,
        length_encCheckLoopRes_waiting, List.length_nil] <;>
      omega

/-- `verifyB2Loop` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem mulOppt_verifyB2Loop {α : Type} {ea : α ↪ List Bool}
    {lim c κ mId j k : α → ℕ} {R : α → Bool} {rMasks uMasks es : α → List Bool}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (hR : ComputableInPolyTime R ea encBool)
    (hrM : ComputableInPolyTime rMasks ea encBits) (huM : ComputableInPolyTime uMasks ea encBits)
    (hes : ComputableInPolyTime es ea encBits) (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encCheckLoopRes fun a =>
      mulLow (lim a)
        (verifyB2Loop (c a) (κ a) (mId a) (j a) (R a) (rMasks a) (uMasks a) (es a) (k a)) := by
  let eP := encProd ea (encProd encUnary encCheckLoopRes)
  let ha : ComputableInPolyTime Prod.fst eP ea := .fst _ _
  let ht : ComputableInPolyTime (fun p : α × (ℕ × CheckLoopRes) => p.2.1) eP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  let hpr : ComputableInPolyTime (fun p : α × (ℕ × CheckLoopRes) => p.2.2) eP encCheckLoopRes :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  have hKt := ComputableInPolyTime.unary_add' (computable_mulCheckReps_unary (hκ.comp ha)) ht
  have he := ComputableInPolyTime.bitsGetDWithInput (hes.comp ha) ht false
  have hrt := ComputableInPolyTime.bitsGetDWithInput (hrM.comp ha) hKt false
  have hut := ComputableInPolyTime.bitsGetDWithInput (huM.comp ha)
    (ComputableInPolyTime.unary_add' hKt (.const 1)) false
  have hu0 := ComputableInPolyTime.bitsGetDWithInput (huM.comp ha) (.const 0) false
  have hy : ComputableInPolyTime (fun p : α × (ℕ × CheckLoopRes) =>
      (rMasks p.1).getD (mulCheckReps (κ p.1) + p.2.1) false ^^
        ((es p.1).getD p.2.1 false && R p.1)) eP encBool := by realize_ppt
  have hA : ComputableInPolyTime (fun p : α × (ℕ × CheckLoopRes) =>
      (uMasks p.1).getD (mulCheckReps (κ p.1) + p.2.1 + 1) false ^^
        ((es p.1).getD p.2.1 false && (uMasks p.1).getD 0 false)) eP encBool := by realize_ppt
  have hlin := computable_linB2_with (hc.comp ha) (hκ.comp ha) (hm.comp ha) (hj.comp ha) ht he hy
  have hq : ComputableInPolyTime (fun p : α × (ℕ × CheckLoopRes) =>
      HComAndInput.queryOpen (linB2 (c p.1) (κ p.1) (mId p.1) (j p.1) p.2.1
        ((es p.1).getD p.2.1 false)
        ((rMasks p.1).getD (mulCheckReps (κ p.1) + p.2.1) false ^^
          ((es p.1).getD p.2.1 false && R p.1)))) eP encHComAndInput := by realize_ppt
  have hpost := computable_verifyB2Combine.comp
    ((hA.comp (ComputableInPolyTime.fst eP encOptAndOut)).prod
      (ComputableInPolyTime.snd eP encOptAndOut))
  have hbody := mulOppt_bind (mulOppt_qHComAnd (hlim.comp ha) (.const 0) hq) (mulOppt_pure hpost)
  have hstep : IsOraclePPTOn eP encCheckLoopRes fun p =>
      mulLow (lim p.1)
        (verifyB2Step (c p.1) (κ p.1) (mId p.1) (j p.1) (R p.1) (rMasks p.1) (uMasks p.1) (es p.1)
          p.2.1 p.2.2) :=
    (mulOppt_cond (cond := fun p : α × (ℕ × CheckLoopRes) => checkResTag p.2.2 == 1)
      (by realize_ppt) hbody (mulOppt_pure hpr)).congr fun ⟨_, _, prev⟩ _ _ _ => by
        cases prev <;> rfl
  exact mulOppt_natLoop (.passed [])
    (fun a => verifyB2Step (c a) (κ a) (mId a) (j a) (R a) (rMasks a) (uMasks a) (es a))
    (fun a => verifyB2Loop (c a) (κ a) (mId a) (j a) (R a) (rMasks a) (uMasks a) (es a))
    (fun _ => rfl) (fun a => verifyB2Loop_succ _ _ _ _ _ _ _ _) hk hstep 2
    (fun a => verifyB2Step_grow (lim a) _ _ _ _ _ _ _ _)

end Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal

end
