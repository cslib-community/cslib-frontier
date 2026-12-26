/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RangeFold
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-Time Certificates for Pure `hComMulSimWord` Helpers

Certifies `ComputableInPolyTime` (in composed `{γ} {eg : γ ↪ List Bool}` form, avoiding nested
positional tuple projections) for the pure helpers, layout functions, range-indexed folds, and
`MulOTWordState` transitions in `HComMulSimWord.Core` (#1212) needed by downstream `HComMulSimWord`
simulator complexity proofs.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.extractHComBack`: project `HComMulBackR` to
  `Option HComAndOutput`.
* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.checkLoopToPoll`: collapse `CheckLoopRes`
  to the finite `OpenPoll` summary.

## Main results

* Finite instances `finite_openPoll` and `finite_otBackdoor`.
* Composed `ComputableInPolyTime` certificates (in the internal simulator namespace) for `Fin 2`
  predicates, `HComAndWordState.stepInput`/`stepBackdoor`, `HCom2WordState.bank`, `mulCheckReps`,
  `mulOTLen`, `mulSlotStride`, `slotR`–`slotRecvV`, `linD`, `linE`, `linCheckU`, `linCheckV`,
  `MulSpec.inBounds`, `lookupMulReq`, `HComMulOutput.toAnd?`, `classifyOpen`, `classifyOT`,
  `extractMulReq`, `extractHComBack`, `checkLoopToPoll`, `finish1Poll`, `deriveV`, `deriveA?`,
  `extractShare0`, `extractShare1`, `allLookupTrue`, `allContainsPair`, `andSlotIsIdle`,
  `andSlotIsVerified`, `commitZerosRangeWord`, `pollRangeWord`,
  `setOpenedPairWord`, `verifyB2SimWord`, `check1Outcome`, `check2Outcome`,
  `MulOTWordState.recvOut`/`stepIn`/`stepBack`, `populateP1ChoicesWord`, `sub1LazyGuard`,
  `simStartOT0Pure`, and `OTInput.choose`.

## Scope and guarantees

Operates inside the two-party static-corruption pull-based word-port UC model; no equivalence with
[Canetti2020] interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

open Turing.MultiTapeTM

/-! ### Finite instances and basic primitives -/

/-- `OpenPoll` is finite (four values). -/
theorem finite_openPoll : Finite OpenPoll :=
  Finite.of_equiv _ openPollEquiv.symm

/-- `OTBackdoor` is finite (three values). -/
theorem finite_otBackdoor : Finite OTBackdoor :=
  Finite.of_equiv _ otBackdoorEquiv.symm

attribute [local instance] finite_openPoll finite_otBackdoor

/-- `HComMulBackR` projection used by `qIdealHComBack`. -/
@[expose] def extractHComBack : HComMulBackR → Option HComAndOutput
  | .hcomAnd o => o
  | _ => none

/-- `CheckLoopRes` collapsed to `OpenPoll` (`passed _ ↦ opened true`). -/
@[expose] def checkLoopToPoll : CheckLoopRes → OpenPoll
  | .waiting => .waiting
  | .passed _ => .opened true
  | .failed => .aborted

/-- `decide (i x = 0)` in composed form. -/
@[local fun_prop]
theorem cpt_fin2_eq0 {γ : Type} {eg : γ ↪ List Bool} {i : γ → Fin 2}
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => decide (i x = 0)) eg encBool :=
  (ComputableInPolyTime.of_finite (fun a : Fin 2 => decide (a = 0))).comp hi

/-- `1 - i x` in composed form. -/
@[local fun_prop]
theorem cpt_fin2_opp {γ : Type} {eg : γ ↪ List Bool} {i : γ → Fin 2}
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => 1 - i x) eg (encFinEnum (Fin 2)) :=
  (ComputableInPolyTime.of_finite (fun a : Fin 2 => 1 - a)).comp hi

/-- `decide (i x ∈ C)` in composed form for a fixed `C : Finset (Fin 2)`. -/
@[local fun_prop]
theorem cpt_fin2_mem (C : Finset (Fin 2)) {γ : Type} {eg : γ ↪ List Bool} {i : γ → Fin 2}
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => decide (i x ∈ C)) eg encBool :=
  (ComputableInPolyTime.of_finite (fun a : Fin 2 => decide (a ∈ C))).comp hi

/-- `decide (i x ∉ C)` in composed form for a fixed `C : Finset (Fin 2)`. -/
@[local fun_prop]
theorem cpt_fin2_notMem (C : Finset (Fin 2)) {γ : Type} {eg : γ ↪ List Bool} {i : γ → Fin 2}
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => decide (i x ∉ C)) eg encBool :=
  (ComputableInPolyTime.of_finite (fun a : Fin 2 => decide (a ∉ C))).comp hi

@[local fun_prop]
private theorem cpt_bits_getD {γ : Type} {eg : γ ↪ List Bool}
    {xs : γ → List Bool} {t : γ → ℕ}
    (hxs : ComputableInPolyTime xs eg encBits) (ht : ComputableInPolyTime t eg encUnary) :
    ComputableInPolyTime (fun x => (xs x).getD (t x) false) eg encBool :=
  ((ComputableInPolyTime.optionGetD encBool).comp
    ((ComputableInPolyTime.bitsGetElem? hxs ht).prod (.const false))).of_enc_eq fun x => by
    simp [List.getD_eq_getElem?_getD]

/-- `HComAndWordState.stepInput` in composed form. -/
@[local fun_prop]
theorem cpt_hcomAnd_stepInput {γ : Type} {eg : γ ↪ List Bool}
    {h : γ → HComAndWordState} {i : γ → Fin 2} {q : γ → HComAndInput}
    (hh : ComputableInPolyTime h eg encHComAndWordState)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2)))
    (hq : ComputableInPolyTime q eg encHComAndInput) :
    ComputableInPolyTime (fun x => (h x).stepInput (i x) (q x)) eg
      (encProd (encSilentOption encHComAndOutput) encHComAndWordState) := by
  have harg : ComputableInPolyTime (fun x => ((i x, q x), h x)) eg
      (encProd (encProd (encFinEnum (Fin 2)) encHComAndInput) encHComAndWordState) := by
    realize_ppt
  exact computable_hcomAndWord_stepInput.comp harg

/-- `HComAndWordState.stepBackdoor` in composed form. -/
@[local fun_prop]
theorem cpt_hcomAnd_stepBackdoor {γ : Type} {eg : γ ↪ List Bool}
    {h : γ → HComAndWordState} {q : γ → HComAndBackdoor}
    (hh : ComputableInPolyTime h eg encHComAndWordState)
    (hq : ComputableInPolyTime q eg encHComAndBackdoor) :
    ComputableInPolyTime (fun x => (h x).stepBackdoor (q x)) eg
      (encProd (encSilentOption encHComAndOutput) encHComAndWordState) :=
  computable_hcomAndWord_stepBackdoor.comp (hq.prod hh)

/-- `HCom2WordState.bank` in composed form. -/
@[local fun_prop]
theorem cpt_hcom2_bank {γ : Type} {eg : γ ↪ List Bool}
    {h : γ → HCom2WordState} {i : γ → Fin 2}
    (hh : ComputableInPolyTime h eg encHCom2WordState)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (h x).bank (i x)) eg encHComWordState := by
  realize_ppt [HCom2WordState.bank]

@[local fun_prop]
private theorem cpt_hcom2_setBank {γ : Type} {eg : γ ↪ List Bool}
    {h : γ → HCom2WordState} {i : γ → Fin 2} {b : γ → HComWordState}
    (hh : ComputableInPolyTime h eg encHCom2WordState)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2)))
    (hb : ComputableInPolyTime b eg encHComWordState) :
    ComputableInPolyTime (fun x => (h x).setBank (i x) (b x)) eg encHCom2WordState := by
  realize_ppt [HCom2WordState.setBank]

/-! ### Parameter schedule, slot layout, and linear-opening lists -/

/-- `mulCheckReps` from unary `κ` to unary. -/
@[local fun_prop]
theorem cpt_mulCheckReps_u {γ : Type} {eg : γ ↪ List Bool} {κ : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary) :
    ComputableInPolyTime (fun x => mulCheckReps (κ x)) eg encUnary := by
  realize_ppt [mulCheckReps]

/-- `mulOTLen` from unary `κ` to unary. -/
@[local fun_prop]
theorem cpt_mulOTLen_u {γ : Type} {eg : γ ↪ List Bool} {κ : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary) :
    ComputableInPolyTime (fun x => mulOTLen (κ x)) eg encUnary := by
  realize_ppt [mulOTLen]

/-- `mulCheckReps` from unary `κ` to binary `encNat`. -/
@[local fun_prop]
theorem cpt_mulCheckReps_b {γ : Type} {eg : γ ↪ List Bool} {κ : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary) :
    ComputableInPolyTime (fun x => mulCheckReps (κ x)) eg encNat :=
  ComputableInPolyTime.unary_to_binary.comp (cpt_mulCheckReps_u hκ)

/-- `mulOTLen` from unary `κ` to binary `encNat`. -/
@[local fun_prop]
theorem cpt_mulOTLen_b {γ : Type} {eg : γ ↪ List Bool} {κ : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary) :
    ComputableInPolyTime (fun x => mulOTLen (κ x)) eg encNat :=
  ComputableInPolyTime.unary_to_binary.comp (cpt_mulOTLen_u hκ)

/-- `mulSlotStride` from unary `κ` to binary `encNat`. -/
@[local fun_prop]
theorem cpt_mulSlotStride_b {γ : Type} {eg : γ ↪ List Bool} {κ : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary) :
    ComputableInPolyTime (fun x => mulSlotStride (κ x)) eg encNat := by
  have hK := cpt_mulCheckReps_b hκ
  have hL := cpt_mulOTLen_b hκ
  realize_ppt [mulSlotStride]

/-- `slotR` in composed form (unary `κ`, binary `c, mId`). -/
@[local fun_prop]
theorem cpt_slotR {γ : Type} {eg : γ ↪ List Bool} {c κ mId : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) :
    ComputableInPolyTime (fun x => slotR (c x) (κ x) (mId x)) eg encNat := by
  have hs := cpt_mulSlotStride_b hκ
  realize_ppt [slotR]

/-- `slotMaskR` in composed form (unary `κ`, binary `c, mId, j, t`). -/
@[local fun_prop]
theorem cpt_slotMaskR {γ : Type} {eg : γ ↪ List Bool} {c κ mId j t : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (ht : ComputableInPolyTime t eg encNat) :
    ComputableInPolyTime (fun x => slotMaskR (c x) (κ x) (mId x) (j x) (t x)) eg encNat := by
  have hR := cpt_slotR hc hκ hm
  have hL := cpt_mulOTLen_b hκ
  realize_ppt [slotMaskR]

/-- `slotMaskU` in composed form (unary `κ`, binary `c, mId, j, t`). -/
@[local fun_prop]
theorem cpt_slotMaskU {γ : Type} {eg : γ ↪ List Bool} {c κ mId j t : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (ht : ComputableInPolyTime t eg encNat) :
    ComputableInPolyTime (fun x => slotMaskU (c x) (κ x) (mId x) (j x) (t x)) eg encNat := by
  have hR := cpt_slotR hc hκ hm
  have hK := cpt_mulCheckReps_b hκ
  have hL := cpt_mulOTLen_b hκ
  realize_ppt [slotMaskU]

/-- `slotChoiceC` in composed form (unary `κ`, binary `c, mId, j`). -/
@[local fun_prop]
theorem cpt_slotChoiceC {γ : Type} {eg : γ ↪ List Bool} {c κ mId j : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat) :
    ComputableInPolyTime (fun x => slotChoiceC (c x) (κ x) (mId x) (j x)) eg encNat := by
  have hR := cpt_slotR hc hκ hm
  have hL := cpt_mulOTLen_b hκ
  realize_ppt [slotChoiceC]

/-- `slotRecvV` in composed form (unary `κ`, binary `c, mId, j, t`). -/
@[local fun_prop]
theorem cpt_slotRecvV {γ : Type} {eg : γ ↪ List Bool} {c κ mId j t : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (ht : ComputableInPolyTime t eg encNat) :
    ComputableInPolyTime (fun x => slotRecvV (c x) (κ x) (mId x) (j x) (t x)) eg encNat := by
  have hR := cpt_slotR hc hκ hm
  have hL := cpt_mulOTLen_b hκ
  realize_ppt [slotRecvV]

@[local fun_prop]
private theorem cpt_linYShift {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j shift t : γ → ℕ} {e : γ → Bool}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (hsh : ComputableInPolyTime shift eg encNat) (ht : ComputableInPolyTime t eg encNat)
    (he : ComputableInPolyTime e eg encBool) :
    ComputableInPolyTime (fun x => linYShift (c x) (κ x) (mId x) (j x) (shift x) (t x) (e x))
      eg (encList encNat) := by
  realize_ppt [linYShift]

@[local fun_prop]
private theorem cpt_linAShift {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j shift t : γ → ℕ} {e : γ → Bool}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (hsh : ComputableInPolyTime shift eg encNat) (ht : ComputableInPolyTime t eg encNat)
    (he : ComputableInPolyTime e eg encBool) :
    ComputableInPolyTime (fun x => linAShift (c x) (κ x) (mId x) (j x) (shift x) (t x) (e x))
      eg (encList encNat) := by
  realize_ppt [linAShift]

@[local fun_prop]
private theorem cpt_linB2 {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j t : γ → ℕ} {e y : γ → Bool}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (ht : ComputableInPolyTime t eg encNat) (he : ComputableInPolyTime e eg encBool)
    (hy : ComputableInPolyTime y eg encBool) :
    ComputableInPolyTime (fun x => linB2 (c x) (κ x) (mId x) (j x) (t x) (e x) (y x))
      eg (encList encNat) := by
  have hK := cpt_mulCheckReps_b hκ
  realize_ppt [linB2]

@[local fun_prop]
private theorem cpt_strideSlots {γ : Type} {eg : γ ↪ List Bool} {base stride K : γ → ℕ}
    (hb : ComputableInPolyTime base eg encNat) (hs : ComputableInPolyTime stride eg encNat)
    (hK : ComputableInPolyTime K eg encUnary) :
    ComputableInPolyTime (fun x => strideSlots (base x) (stride x) (K x))
      eg (encList encNat) :=
  ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range_binary' hK) (by realize_ppt)

/-- `linD` in composed form. -/
@[local fun_prop]
theorem cpt_linD {γ : Type} {eg : γ ↪ List Bool} {c κ mId idA : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hi : ComputableInPolyTime idA eg encNat) :
    ComputableInPolyTime (fun x => linD (c x) (κ x) (mId x) (idA x)) eg (encList encNat) := by
  realize_ppt [linD]

/-- `linE` in composed form. -/
@[local fun_prop]
theorem cpt_linE {γ : Type} {eg : γ ↪ List Bool} {c κ mId idB : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hi : ComputableInPolyTime idB eg encNat) :
    ComputableInPolyTime (fun x => linE (c x) (κ x) (mId x) (idB x)) eg (encList encNat) := by
  have hmap : ComputableInPolyTime
      (fun x => (List.range (mulCheckReps (κ x))).map (slotChoiceC (c x) (κ x) (mId x)))
      eg (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range_binary' (cpt_mulCheckReps_u hκ))
      (by realize_ppt)
  realize_ppt [linE]

/-- `linCheckU` in composed form. -/
@[local fun_prop]
theorem cpt_linCheckU {γ : Type} {eg : γ ↪ List Bool} {c κ mId idU : γ → ℕ} {e : γ → Bool}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hi : ComputableInPolyTime idU eg encNat)
    (he : ComputableInPolyTime e eg encBool) :
    ComputableInPolyTime (fun x => linCheckU (c x) (κ x) (mId x) (idU x) (e x))
      eg (encList encNat) := by
  have hmap : ComputableInPolyTime
      (fun x => (List.range (mulCheckReps (κ x))).map (fun j => slotMaskU (c x) (κ x) (mId x) j 0))
      eg (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range_binary' (cpt_mulCheckReps_u hκ))
      (by realize_ppt)
  realize_ppt [linCheckU]

/-- `linCheckV` in composed form. -/
@[local fun_prop]
theorem cpt_linCheckV {γ : Type} {eg : γ ↪ List Bool} {c κ mId idV : γ → ℕ} {d : γ → Bool}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hi : ComputableInPolyTime idV eg encNat)
    (hd : ComputableInPolyTime d eg encBool) :
    ComputableInPolyTime (fun x => linCheckV (c x) (κ x) (mId x) (idV x) (d x))
      eg (encList encNat) := by
  have hV : ComputableInPolyTime
      (fun x => (List.range (mulCheckReps (κ x))).map (fun j => slotRecvV (c x) (κ x) (mId x) j 0))
      eg (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range_binary' (cpt_mulCheckReps_u hκ))
      (by realize_ppt)
  have hC : ComputableInPolyTime
      (fun x => (List.range (mulCheckReps (κ x))).map (slotChoiceC (c x) (κ x) (mId x)))
      eg (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range_binary' (cpt_mulCheckReps_u hκ))
      (by realize_ppt)
  realize_ppt [linCheckV]

/-! ### Wire classifiers, `lookupMulReq`, and bit-vector helpers -/

/-- `MulSpec.inBounds` in composed form. -/
@[local fun_prop]
theorem cpt_mulSpec_inBounds {γ : Type} {eg : γ ↪ List Bool} {c : γ → ℕ} {sp : γ → MulSpec}
    (hc : ComputableInPolyTime c eg encNat) (hsp : ComputableInPolyTime sp eg encMulSpec) :
    ComputableInPolyTime (fun x => (sp x).inBounds (c x)) eg encBool := by
  have h : ComputableInPolyTime (fun x =>
      decide ((sp x).idA < c x) && decide ((sp x).idB < c x) &&
      decide ((sp x).idU < c x) && decide ((sp x).idV < c x) &&
      !decide ((sp x).idU = (sp x).idA) && !decide ((sp x).idV = (sp x).idB)) eg encBool := by
    realize_ppt
  exact h.of_enc_eq fun x => congrArg encBool (by
    apply Bool.eq_iff_iff.mpr
    simp [MulSpec.inBounds, and_assoc])

/-- `lookupMulReq` in composed form. -/
@[local fun_prop]
theorem cpt_lookupMulReq {γ : Type} {eg : γ ↪ List Bool}
    {c : γ → ℕ} {l : γ → List (ℕ × MulSpec)} {mId : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat)
    (hl : ComputableInPolyTime l eg (encList (encProd encNat encMulSpec)))
    (hm : ComputableInPolyTime mId eg encNat) :
    ComputableInPolyTime (fun x => lookupMulReq (c x) (l x) (mId x))
      eg (encSilentOption encMulSpec) := by
  realize_ppt [lookupMulReq]

/-- `HComMulOutput.toAnd?` is computable in polynomial time. -/
@[local fun_prop]
theorem cpt_toAnd? :
    ComputableInPolyTime HComMulOutput.toAnd? encHComMulOutput
      (encSilentOption encHComAndOutput) := by
  have h := encHComMulOutput_elim_polyTime (encP := encUnit)
    (g0 := fun p : Unit × ℕ => some (HComAndOutput.committed p.2))
    (g1 := fun p : Unit × (List ℕ × Bool) => some (HComAndOutput.openedLin p.2.1 p.2.2))
    (g2 := fun p : Unit × (Fin 2 × ℕ × ℕ × ℕ) =>
      let t := p.2
      let r := t.2
      some (HComAndOutput.andVerified t.1 r.1 r.2.1 r.2.2))
    (g3 := fun _ : Unit × (ℕ × Bool) => (none : Option HComAndOutput))
    (g4 := fun _ : Unit × Unit => some HComAndOutput.aborted)
    (show ComputableInPolyTime _ (encProd encUnit encNat) (encSilentOption encHComAndOutput) by
      realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (h.comp ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun x => by
    cases x <;> rfl

/-- `classifyOpen` in composed form. -/
@[local fun_prop]
theorem cpt_classifyOpen {γ : Type} {eg : γ ↪ List Bool} {o : γ → Option HComAndOutput}
    (ho : ComputableInPolyTime o eg (encSilentOption encHComAndOutput)) :
    ComputableInPolyTime (fun x => classifyOpen (o x)) eg encOpenPoll := by
  have hOne : ComputableInPolyTime (fun a : HComAndOutput => classifyOpen (some a))
      encHComAndOutput encOpenPoll := by
    have h := encHComAndOutput_elim_polyTime (encP := encUnit) (encE := encOpenPoll)
      (g0 := fun _ : Unit × ℕ => OpenPoll.waiting)
      (g1 := fun p : Unit × (List ℕ × Bool) => OpenPoll.opened p.2.2)
      (g2 := fun _ : Unit × (Fin 2 × ℕ × ℕ × ℕ) => OpenPoll.waiting)
      (g3 := fun _ : Unit × Unit => OpenPoll.aborted)
      (.const OpenPoll.waiting)
      (encOpenPoll_opened_polyTime (by realize_ppt))
      (.const OpenPoll.waiting) (.const OpenPoll.aborted)
    have harg : ComputableInPolyTime (fun a : HComAndOutput => ((), a))
        encHComAndOutput (encProd encUnit encHComAndOutput) := by realize_ppt
    exact (h.comp harg).of_enc_eq fun a => by cases a <;> rfl
  have harg' : ComputableInPolyTime (fun p : γ × HComAndOutput => p.2)
      (encProd eg encHComAndOutput) encHComAndOutput := by realize_ppt
  exact (ComputableInPolyTime.optionElimWithInput ho (.const OpenPoll.waiting)
    (hOne.comp harg')).of_enc_eq fun x => by cases o x <;> rfl

/-- `classifyOT` in composed form (unary `L`). -/
@[local fun_prop]
theorem cpt_classifyOT {γ : Type} {eg : γ ↪ List Bool}
    {L : γ → ℕ} {o : γ → Option (OTOutput (List Bool))}
    (hL : ComputableInPolyTime L eg encUnary)
    (ho : ComputableInPolyTime o eg (encSilentOption encOTBitsOutput)) :
    ComputableInPolyTime (fun x => classifyOT (L x) (o x)) eg encOpenPoll := by
  have hEq : ComputableInPolyTime (otOutputEquiv (List Bool)) encOTBitsOutput
      (encSilentOption encBits) := .of_eq fun _ => rfl
  have hSome : ComputableInPolyTime
      (fun p : γ × OTOutput (List Bool) => classifyOT (L p.1) (some p.2))
      (encProd eg encOTBitsOutput) encOpenPoll := by
    have hlen : ComputableInPolyTime
        (fun q : (γ × OTOutput (List Bool)) × List Bool =>
          OpenPoll.opened (decide (q.2.length = L q.1.1)))
        (encProd (encProd eg encOTBitsOutput) encBits) encOpenPoll := by
      have hbeq : ComputableInPolyTime
          (fun q : (γ × OTOutput (List Bool)) × List Bool => q.2.length == L q.1.1)
          (encProd (encProd eg encOTBitsOutput) encBits) encBool := by realize_ppt
      exact (encOpenPoll_opened_polyTime hbeq).of_enc_eq fun q =>
        congrArg (fun b => encOpenPoll (OpenPoll.opened b))
          (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, beq_iff_eq]))
    exact (ComputableInPolyTime.optionElimWithInput
      (body := fun (p : γ × OTOutput (List Bool)) (bs : List Bool) =>
        OpenPoll.opened (decide (bs.length = L p.1)))
      (hEq.comp (.snd _ _)) (.const OpenPoll.aborted) hlen).of_enc_eq fun ⟨_, a⟩ => by
        cases a <;> rfl
  exact (ComputableInPolyTime.optionElimWithInput ho (.const OpenPoll.waiting) hSome).of_enc_eq
    fun x => by cases o x <;> rfl

/-- `extractMulReq` for a fixed party `i : Fin 2`. -/
@[local fun_prop]
theorem cpt_extractMulReq (i : Fin 2) {γ : Type} {eg : γ ↪ List Bool} {r : γ → HComMulBackR}
    (hr : ComputableInPolyTime r eg encHComMulBackR) :
    ComputableInPolyTime (fun x => extractMulReq (r x) i) eg (encSilentOption encMulSpec) := by
  have hpair : ComputableInPolyTime (fun req : Fin 2 → Option MulSpec => (req 0, req 1))
      encMulReq (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec)) :=
    .of_eq fun _ => rfl
  have hproj : ComputableInPolyTime (fun req : Fin 2 → Option MulSpec => req i)
      encMulReq (encSilentOption encMulSpec) := by
    fin_cases i
    · have hf : ComputableInPolyTime
          (fun p : Option MulSpec × Option MulSpec => p.1)
          (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec))
          (encSilentOption encMulSpec) := by realize_ppt
      exact hf.comp hpair
    · have hs : ComputableInPolyTime
          (fun p : Option MulSpec × Option MulSpec => p.2)
          (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec))
          (encSilentOption encMulSpec) := by realize_ppt
      exact hs.comp hpair
  have hOne : ComputableInPolyTime (fun a : HComMulBackR => extractMulReq a i)
      encHComMulBackR (encSilentOption encMulSpec) := by
    have h := encHComMulBackR_elim_polyTime (encP := encUnit) (encE := encSilentOption encMulSpec)
      (g0 := fun _ : Unit × Option HComAndOutput => (none : Option MulSpec))
      (g1 := fun p : Unit × ((Fin 2 → Option MulSpec) × Bool × (Fin 2 → Bool) × (Fin 2 → Bool)) =>
        p.2.1 i)
      (g2 := fun _ : Unit × Unit => (none : Option MulSpec))
      (.const none) (hproj.comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))) (.const none)
    have harg : ComputableInPolyTime (fun a : HComMulBackR => ((), a))
        encHComMulBackR (encProd encUnit encHComMulBackR) := by realize_ppt
    exact (h.comp harg).of_enc_eq fun a => by cases a <;> rfl
  exact hOne.comp hr

/-- `extractHComBack` is computable in polynomial time. -/
@[local fun_prop]
theorem cpt_extractHComBack :
    ComputableInPolyTime extractHComBack encHComMulBackR (encSilentOption encHComAndOutput) := by
  have h := encHComMulBackR_elim_polyTime (encP := encUnit)
    (encE := encSilentOption encHComAndOutput)
    (g0 := fun p : Unit × Option HComAndOutput => p.2)
    (g1 := fun _ : Unit × ((Fin 2 → Option MulSpec) × Bool × (Fin 2 → Bool) × (Fin 2 → Bool)) =>
      (none : Option HComAndOutput))
    (g2 := fun _ : Unit × Unit => (none : Option HComAndOutput))
    (by realize_ppt) (.const none) (.const none)
  have harg : ComputableInPolyTime (fun a : HComMulBackR => ((), a))
      encHComMulBackR (encProd encUnit encHComMulBackR) := by realize_ppt
  exact (h.comp harg).of_enc_eq fun a => by cases a <;> rfl

/-- `checkLoopToPoll` in composed form. -/
@[local fun_prop]
theorem cpt_checkLoopToPoll {γ : Type} {eg : γ ↪ List Bool} {r : γ → CheckLoopRes}
    (hr : ComputableInPolyTime r eg encCheckLoopRes) :
    ComputableInPolyTime (fun x => checkLoopToPoll (r x)) eg encOpenPoll := by
  have h := encCheckLoopRes_elim_polyTime (encP := encUnit) (encE := encOpenPoll)
    (g0 := fun _ : Unit × Unit => OpenPoll.waiting)
    (g1 := fun _ : Unit × List Bool => OpenPoll.opened true)
    (g2 := fun _ : Unit × Unit => OpenPoll.aborted)
    (.const _) (.const _) (.const _)
  exact ((h.comp (by realize_ppt : ComputableInPolyTime (fun a : CheckLoopRes => ((), a))
    encCheckLoopRes _)).of_enc_eq (g := checkLoopToPoll) fun a => by cases a <;> rfl).comp hr

/-- `finish1Poll` in composed form. -/
@[local fun_prop]
theorem cpt_finish1Poll {γ : Type} {eg : γ ↪ List Bool}
    {pd pw : γ → OpenPoll} {e : γ → Bool}
    (hpd : ComputableInPolyTime pd eg encOpenPoll)
    (hpw : ComputableInPolyTime pw eg encOpenPoll)
    (he : ComputableInPolyTime e eg encBool) :
    ComputableInPolyTime (fun x => finish1Poll (pd x) (pw x) (e x)) eg encOpenPoll := by
  have hfin : ComputableInPolyTime
      (fun p : (OpenPoll × OpenPoll) × Bool => finish1Poll p.1.1 p.1.2 p.2)
      (encProd (encProd encOpenPoll encOpenPoll) encBool) encOpenPoll := .of_finite _
  have harg : ComputableInPolyTime (fun x => ((pd x, pw x), e x)) eg
      (encProd (encProd encOpenPoll encOpenPoll) encBool) := by realize_ppt
  exact hfin.comp harg

@[local fun_prop]
private theorem cpt_fitOTMessages {γ : Type} {eg : γ ↪ List Bool}
    {l : γ → ℕ} {m : γ → OTMessages (List Bool)}
    (hl : ComputableInPolyTime l eg encUnary) (hm : ComputableInPolyTime m eg encOTBitsMsgs) :
    ComputableInPolyTime (fun x => fitOTMessages (l x) (m x)) eg encOTBitsMsgs := by
  have hfit (xs : γ → List Bool) (hxs : ComputableInPolyTime xs eg encBits) :
      ComputableInPolyTime (fun x => List.ofFn (BitString.ofList (l x) (xs x))) eg encBits :=
    (ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hl)
      (by realize_ppt : ComputableInPolyTime (fun p : γ × ℕ => (xs p.1).getD p.2 false)
        (encProd eg encUnary) encBool)).of_enc_eq fun x =>
      congrArg encBits (List.map_range_eq_ofFn (l x) (fun t => (xs x).getD t false)).symm
  have hm₀ := hfit (fun x => (m x).m₀) (by realize_ppt)
  have hm₁ := hfit (fun x => (m x).m₁) (by realize_ppt)
  realize_ppt [fitOTMessages]

@[local fun_prop]
private theorem cpt_otMsgs_select {γ : Type} {eg : γ ↪ List Bool}
    {m : γ → OTMessages (List Bool)} {b : γ → Bool}
    (hm : ComputableInPolyTime m eg encOTBitsMsgs) (hb : ComputableInPolyTime b eg encBool) :
    ComputableInPolyTime (fun x => (m x).select (b x)) eg encBits := by
  realize_ppt [OTMessages.select]

/-- `deriveV` in composed form (unary `K`). -/
@[local fun_prop]
theorem cpt_deriveV {γ : Type} {eg : γ ↪ List Bool}
    {K : γ → ℕ} {v0 c' : γ → Bool} {tr : γ → ChalTriple}
    (hK : ComputableInPolyTime K eg encUnary) (hv0 : ComputableInPolyTime v0 eg encBool)
    (hc' : ComputableInPolyTime c' eg encBool) (htr : ComputableInPolyTime tr eg encChalTriple) :
    ComputableInPolyTime (fun x => deriveV (K x) (v0 x) (c' x) (tr x)) eg encBits :=
  ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hK) (by realize_ppt)

@[local fun_prop]
private theorem cpt_deriveA {γ : Type} {eg : γ ↪ List Bool}
    {K vShift : γ → ℕ} {c' : γ → Bool} {vs es ys : γ → List Bool}
    (hK : ComputableInPolyTime K eg encUnary) (hsh : ComputableInPolyTime vShift eg encUnary)
    (hc' : ComputableInPolyTime c' eg encBool) (hvs : ComputableInPolyTime vs eg encBits)
    (hes : ComputableInPolyTime es eg encBits) (hys : ComputableInPolyTime ys eg encBits) :
    ComputableInPolyTime (fun x => deriveA (K x) (vShift x) (c' x) (vs x) (es x) (ys x))
      eg encBits :=
  ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hK) (by realize_ppt)

/-- `deriveA?` in composed form for a fixed corruption set `C`. -/
@[local fun_prop]
theorem cpt_deriveA? (C : Finset (Fin 2)) {γ : Type} {eg : γ ↪ List Bool}
    {κ vShift : γ → ℕ} {ot : γ → MulOTWordState} {sid : γ → MulOTSID} {es ys : γ → List Bool}
    (hκ : ComputableInPolyTime κ eg encUnary) (hsh : ComputableInPolyTime vShift eg encUnary)
    (hot : ComputableInPolyTime ot eg encMulOTWordState)
    (hsid : ComputableInPolyTime sid eg encMulOTSID)
    (hes : ComputableInPolyTime es eg encBits) (hys : ComputableInPolyTime ys eg encBits) :
    ComputableInPolyTime (fun x => deriveA? (κ x) (vShift x) C (ot x) (sid x) (es x) (ys x))
      eg (encSilentOption encBits) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · have hbody : ComputableInPolyTime (fun x =>
        if (ot x).deliv.contains (sid x) && !(ot x).abort.contains (sid x) then
          ((ot x).choice.lookup (sid x)).elim none fun c' =>
            ((ot x).msgs.lookup (sid x)).elim none fun msgs =>
              some (deriveA (mulCheckReps (κ x)) (vShift x) c'
                ((fitOTMessages (mulOTLen (κ x)) msgs).select c') (es x) (ys x))
        else none) eg (encSilentOption encBits) := by
      refine ComputableInPolyTime.ite (by realize_ppt) ?_ (.const none)
      refine ComputableInPolyTime.optionElimWithInput (by realize_ppt) (.const none) ?_
      refine ComputableInPolyTime.optionElimWithInput (by realize_ppt) (.const none) ?_
      realize_ppt
    exact hbody.of_enc_eq fun x => congrArg _ (by
      dsimp only [deriveA?]
      simp only [h1, decide_true, Bool.true_and]
      cases (ot x).choice.lookup (sid x) <;> cases (ot x).msgs.lookup (sid x) <;> rfl)
  · exact (ComputableInPolyTime.const none).of_enc_eq fun x => congrArg _ (by
      simp [deriveA?, h1])

/-- `extractShare1` in composed form. -/
@[local fun_prop]
theorem cpt_extractShare1 {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId : γ → ℕ} {d : γ → Bool} {h : γ → HComAndWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hd : ComputableInPolyTime d eg encBool)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime (fun x => extractShare1 (c x) (κ x) (mId x) (d x) (h x)) eg encBool := by
  have hKu := cpt_mulCheckReps_u hκ
  have hLb := cpt_mulOTLen_b hκ
  have hV1 : ComputableInPolyTime (fun x => xorBitsWord (h x).hcom.bank1.bits
      (strideSlots (slotR (c x) (κ x) (mId x) + 2) (2 * mulOTLen (κ x)) (mulCheckReps (κ x))))
      eg encBool :=
    computable_xorBits_with (read := fun x id => (h x).hcom.bank1.bits.lookup id)
      (by realize_ppt) (by realize_ppt)
  have hC1 : ComputableInPolyTime (fun x => xorBitsWord (h x).hcom.bank1.bits
      (strideSlots (slotR (c x) (κ x) (mId x) + 1) (2 * mulOTLen (κ x)) (mulCheckReps (κ x))))
      eg encBool :=
    computable_xorBits_with (read := fun x id => (h x).hcom.bank1.bits.lookup id)
      (by realize_ppt) (by realize_ppt)
  realize_ppt [extractShare1]

/-- `extractShare0` in composed form. -/
@[local fun_prop]
theorem cpt_extractShare0 {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId : γ → ℕ} {d e : γ → Bool} {h : γ → HComAndWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hd : ComputableInPolyTime d eg encBool)
    (he : ComputableInPolyTime e eg encBool)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime (fun x => extractShare0 (c x) (κ x) (mId x) (d x) (e x) (h x))
      eg encBool := by
  have hKu := cpt_mulCheckReps_u hκ
  have hKb := cpt_mulCheckReps_b hκ
  have hLb := cpt_mulOTLen_b hκ
  have hU0 : ComputableInPolyTime (fun x => xorBitsWord (h x).hcom.bank0.bits
      (strideSlots (slotR (c x) (κ x) (mId x) + 1 + 2 * mulCheckReps (κ x))
        (2 * mulOTLen (κ x)) (mulCheckReps (κ x))))
      eg encBool :=
    computable_xorBits_with (read := fun x id => (h x).hcom.bank0.bits.lookup id)
      (by realize_ppt) (by realize_ppt)
  realize_ppt [extractShare0]

/-! ### `HComAndWordState` probes and `List.range` folds -/

private theorem cpt_foldl_bool {γ : Type} {eg : γ ↪ List Bool}
    {k : γ → ℕ} {step : γ → Bool → ℕ → Bool}
    (hk : ComputableInPolyTime k eg encUnary)
    (hstep : ComputableInPolyTime (fun p : (γ × Bool) × ℕ => step p.1.1 p.1.2 p.2)
      (encProd (encProd eg encBool) encNat) encBool) :
    ComputableInPolyTime (fun x => (List.range (k x)).foldl (step x) true) eg encBool :=
  ComputableInPolyTime.foldlWith_inv .id' (ComputableInPolyTime.range_binary' hk) (.const true)
    hstep (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (size := fun _ => 1) (.const 1) (fun _ b _ => by cases b <;> rfl)

/-- `allLookupTrue` in composed form. -/
@[local fun_prop]
theorem cpt_allLookupTrue {γ : Type} {eg : γ ↪ List Bool}
    {l : γ → List ((ℕ × ℕ) × Bool)} {mId K : γ → ℕ}
    (hl : ComputableInPolyTime l eg (encList (encProd (encProd encNat encNat) encBool)))
    (hm : ComputableInPolyTime mId eg encNat) (hK : ComputableInPolyTime K eg encUnary) :
    ComputableInPolyTime (fun x => allLookupTrue (l x) (mId x) (K x)) eg encBool :=
  cpt_foldl_bool hK (by realize_ppt)

/-- `allContainsPair` in composed form. -/
@[local fun_prop]
theorem cpt_allContainsPair {γ : Type} {eg : γ ↪ List Bool}
    {l : γ → List (ℕ × ℕ)} {mId K : γ → ℕ}
    (hl : ComputableInPolyTime l eg (encList (encProd encNat encNat)))
    (hm : ComputableInPolyTime mId eg encNat) (hK : ComputableInPolyTime K eg encUnary) :
    ComputableInPolyTime (fun x => allContainsPair (l x) (mId x) (K x)) eg encBool :=
  cpt_foldl_bool hK (by realize_ppt)

attribute [local fun_prop] computable_hcomAndWord_setBankBit computable_hcomAndWord_setBankOpened

/-- `andSlotIsIdle` in composed form. -/
@[local fun_prop]
theorem cpt_andSlotIsIdle {γ : Type} {eg : γ ↪ List Bool}
    {h : γ → HComAndWordState} {sender : γ → Fin 2} {idD : γ → ℕ}
    (hh : ComputableInPolyTime h eg encHComAndWordState)
    (hs : ComputableInPolyTime sender eg (encFinEnum (Fin 2)))
    (hi : ComputableInPolyTime idD eg encNat) :
    ComputableInPolyTime (fun x => andSlotIsIdle (h x) (sender x) (idD x)) eg encBool := by
  realize_ppt [andSlotIsIdle, clearBankAbort]

/-- `andSlotIsVerified` in composed form. -/
@[local fun_prop]
theorem cpt_andSlotIsVerified {γ : Type} {eg : γ ↪ List Bool}
    {h : γ → HComAndWordState} {sender : γ → Fin 2} {idD : γ → ℕ}
    (hh : ComputableInPolyTime h eg encHComAndWordState)
    (hs : ComputableInPolyTime sender eg (encFinEnum (Fin 2)))
    (hi : ComputableInPolyTime idD eg encNat) :
    ComputableInPolyTime (fun x => andSlotIsVerified (h x) (sender x) (idD x)) eg encBool := by
  realize_ppt [andSlotIsVerified]

private theorem poly_lin {γ : Type} {eg : γ ↪ List Bool} {f : γ → ℕ} (a b : ℕ)
    (hf : ComputableInPolyTime f eg encNat) :
    PolyBounded (fun x => (eg x).length) (fun x => a * (encNat (f x)).length + b) := by
  growth_poly [hf.polyBounded_length]

private theorem cpt_range_foldl_growth {γ α : Type} {eg : γ ↪ List Bool} {encA : α ↪ List Bool}
    {k : γ → ℕ} {init : γ → α} {step : γ → α → ℕ → α} {bound : γ → ℕ}
    (hk : ComputableInPolyTime k eg encUnary)
    (hinit : ComputableInPolyTime init eg encA)
    (hstep : ComputableInPolyTime (fun p : (γ × α) × ℕ => p.2)
        (encProd (encProd eg encA) encUnary) encNat →
      ComputableInPolyTime (fun p : (γ × α) × ℕ => step p.1.1 p.1.2 p.2)
        (encProd (encProd eg encA) encUnary) encA)
    (hbound : PolyBounded (fun x => (eg x).length) bound)
    (hgrowth : ∀ x acc t, t < k x →
      (encA (step x acc t)).length ≤ (encA acc).length + bound x) :
    ComputableInPolyTime (fun x => (List.range (k x)).foldl (step x) (init x)) eg encA := by
  have hr : ComputableInPolyTime (fun x => List.range (k x)) eg (encList encUnary) := by
    realize_ppt
  have htb : ComputableInPolyTime (fun p : (γ × α) × ℕ => p.2)
      (encProd (encProd eg encA) encUnary) encNat := by realize_ppt
  exact ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encUnary) .id' hr hinit
    (hstep htb) hbound fun x acc t ht => hgrowth x acc t (List.mem_range.mp ht)

@[local fun_prop]
private theorem cpt_setBitsRangeWord (sender : Fin 2) {γ : Type} {eg : γ ↪ List Bool}
    {base k : γ → ℕ} {bs : γ → List Bool} {h : γ → HComAndWordState}
    (hb : ComputableInPolyTime base eg encNat) (hbs : ComputableInPolyTime bs eg encBits)
    (hk : ComputableInPolyTime k eg encUnary)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime (fun x => setBitsRangeWord sender (base x) (bs x) (k x) (h x))
      eg encHComAndWordState := by
  have hkb := ComputableInPolyTime.unary_to_binary.comp hk
  have htop : ComputableInPolyTime (fun x => base x + k x) eg encNat := by realize_ppt
  refine cpt_range_foldl_growth hk hh (fun _ => by realize_ppt)
    (poly_lin 32 40 htop) fun x acc t ht => ?_
  have hle := length_encNat_mono (Nat.add_le_add_left ht.le (base x))
  exact (length_encHComAndWordState_setBankBit_le acc sender (base x + t)
    ((bs x).getD t false)).trans (by omega)

/-- `commitZerosRangeWord` in composed form. -/
@[local fun_prop]
theorem cpt_commitZerosRangeWord (party : Fin 2) {γ : Type} {eg : γ ↪ List Bool}
    {base k : γ → ℕ} {h : γ → HComAndWordState}
    (hb : ComputableInPolyTime base eg encNat) (hk : ComputableInPolyTime k eg encUnary)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime (fun x => commitZerosRangeWord party (base x) (k x) (h x))
      eg encHComAndWordState := by
  have hkb := ComputableInPolyTime.unary_to_binary.comp hk
  have htop : ComputableInPolyTime (fun x => base x + k x) eg encNat := by realize_ppt
  refine cpt_range_foldl_growth hk hh (fun _ => by realize_ppt)
    (poly_lin 64 384 htop) fun x acc t ht => ?_
  have hq : (hcomAndPartyPort.query (party, .commit (base x + t) false)).length ≤
      2 * (encNat (base x + t)).length + 6 := by
    change (encProd (encFinEnum (Fin 2)) encHComAndInput
      (party, .commit (base x + t) false)).length ≤ _
    rw [length_encProd, encHComAndInput_apply]
    enc_len [encFinEnum_fin_apply, encHComAndInput_toSum]
  have hs := length_encHComAndWordState_stepInput_le (party, .commit (base x + t) false) acc
  have hle := length_encNat_mono (Nat.add_le_add_left ht.le (base x))
  dsimp only at hs
  omega

/-- `pollRangeWord` in composed form. -/
@[local fun_prop]
theorem cpt_pollRangeWord (party : Fin 2) {γ : Type} {eg : γ ↪ List Bool}
    {base k : γ → ℕ} {h : γ → HComAndWordState}
    (hb : ComputableInPolyTime base eg encNat) (hk : ComputableInPolyTime k eg encUnary)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime (fun x => pollRangeWord party (base x) (k x) (h x)) eg encBool :=
  cpt_foldl_bool hk (by realize_ppt)

/-- `setOpenedPairWord` in composed form. -/
@[local fun_prop]
theorem cpt_setOpenedPairWord {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j shift k : γ → ℕ} {es ys as : γ → List Bool} {h : γ → HComAndWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (hsh : ComputableInPolyTime shift eg encNat)
    (hes : ComputableInPolyTime es eg encBits) (hys : ComputableInPolyTime ys eg encBits)
    (has : ComputableInPolyTime as eg encBits) (hk : ComputableInPolyTime k eg encUnary)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime
      (fun x => setOpenedPairWord (c x) (κ x) (mId x) (j x) (shift x)
        (es x) (ys x) (as x) (k x) (h x)) eg encHComAndWordState := by
  have hkb := ComputableInPolyTime.unary_to_binary.comp hk
  have htop : ComputableInPolyTime
      (fun x => slotMaskU (c x) (κ x) (mId x) (j x) (shift x + k x + 1)) eg encNat := by
    realize_ppt
  refine cpt_range_foldl_growth hk hh (fun _ => by realize_ppt)
    (poly_lin 256 208 htop) fun x acc t ht => ?_
  have htk : t ≤ k x := ht.le
  have hY : (encList encNat
      (linYShift (c x) (κ x) (mId x) (j x) (shift x) t ((es x).getD t false))).length ≤
      4 * (encNat (slotMaskU (c x) (κ x) (mId x) (j x) (shift x + k x + 1))).length + 2 := by
    have h1 := length_encNat_mono (show slotMaskR (c x) (κ x) (mId x) (j x) (shift x + t) ≤
      slotMaskU (c x) (κ x) (mId x) (j x) (shift x + k x + 1) by
      dsimp only [slotMaskR, slotMaskU]; omega)
    have h2 := length_encNat_mono (show slotR (c x) (κ x) (mId x) ≤
      slotMaskU (c x) (κ x) (mId x) (j x) (shift x + k x + 1) by
      dsimp only [slotMaskU]; omega)
    cases (es x).getD t false <;> enc_len [linYShift, ↓reduceIte, Bool.false_eq_true]
  have hA : (encList encNat
      (linAShift (c x) (κ x) (mId x) (j x) (shift x) t ((es x).getD t false))).length ≤
      4 * (encNat (slotMaskU (c x) (κ x) (mId x) (j x) (shift x + k x + 1))).length + 2 := by
    have h1 := length_encNat_mono (show slotMaskU (c x) (κ x) (mId x) (j x) (shift x + t + 1) ≤
      slotMaskU (c x) (κ x) (mId x) (j x) (shift x + k x + 1) by
      dsimp only [slotMaskU]; omega)
    have h2 := length_encNat_mono (show slotMaskU (c x) (κ x) (mId x) (j x) 0 ≤
      slotMaskU (c x) (κ x) (mId x) (j x) (shift x + k x + 1) by
      dsimp only [slotMaskU]; omega)
    cases (es x).getD t false <;> enc_len [linAShift, ↓reduceIte, Bool.false_eq_true]
  have h1 := length_encHComAndWordState_setBankOpened_le acc 0
    (linYShift (c x) (κ x) (mId x) (j x) (shift x) t ((es x).getD t false))
    ((ys x).getD t false)
  have h2 := length_encHComAndWordState_setBankOpened_le
    (acc.setBankOpened 0 (linYShift (c x) (κ x) (mId x) (j x) (shift x) t ((es x).getD t false))
      ((ys x).getD t false))
    0 (linAShift (c x) (κ x) (mId x) (j x) (shift x) t ((es x).getD t false))
    ((as x).getD t false)
  exact h2.trans (by omega)

private theorem linB2_le_top (c κ mId j k t : ℕ) (ht : t ≤ k) (e y : Bool) :
    (encList encNat (linB2 c κ mId j t e y)).length ≤
      6 * (encNat (slotRecvV c κ mId j (mulCheckReps κ + k + 1))).length + 3 := by
  have h1 := length_encNat_mono (show slotRecvV c κ mId j (mulCheckReps κ + t + 1) ≤
    slotRecvV c κ mId j (mulCheckReps κ + k + 1) by dsimp only [slotRecvV]; omega)
  have h2 := length_encNat_mono (show slotRecvV c κ mId j 0 ≤
    slotRecvV c κ mId j (mulCheckReps κ + k + 1) by dsimp only [slotRecvV]; omega)
  have h3 := length_encNat_mono (show slotChoiceC c κ mId j ≤
    slotRecvV c κ mId j (mulCheckReps κ + k + 1) by dsimp only [slotChoiceC, slotRecvV]; omega)
  cases e <;> cases y <;>
    enc_len [linB2, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.append_nil,
      List.singleton_append]

private theorem cpt_b2_fold {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j k : γ → ℕ} {es ys : γ → List Bool} {h : γ → HComAndWordState}
    {step : γ → HComAndWordState → ℕ → HComAndWordState} {off : ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (hk : ComputableInPolyTime k eg encUnary)
    (hh : ComputableInPolyTime h eg encHComAndWordState)
    (hstep : ComputableInPolyTime (fun p : (γ × HComAndWordState) × ℕ => p.2)
        (encProd (encProd eg encHComAndWordState) encUnary) encNat →
      ComputableInPolyTime (fun p : (γ × HComAndWordState) × ℕ => step p.1.1 p.1.2 p.2)
        (encProd (encProd eg encHComAndWordState) encUnary) encHComAndWordState)
    (hgrowth : ∀ x acc t, t ≤ k x →
      (encHComAndWordState (step x acc t)).length ≤
        (encHComAndWordState acc).length +
          32 * (encList encNat (linB2 (c x) (κ x) (mId x) (j x) t
            ((es x).getD t false) ((ys x).getD t false))).length + off) :
    ComputableInPolyTime (fun x => (List.range (k x)).foldl (step x) (h x))
      eg encHComAndWordState := by
  have hKb := cpt_mulCheckReps_b hκ
  have htop : ComputableInPolyTime
      (fun x => slotRecvV (c x) (κ x) (mId x) (j x) (mulCheckReps (κ x) + k x + 1))
      eg encNat := by realize_ppt
  refine cpt_range_foldl_growth hk hh hstep (poly_lin 192 (96 + off) htop) fun x acc t ht => ?_
  have hB := linB2_le_top (c x) (κ x) (mId x) (j x) (k x) t ht.le
    ((es x).getD t false) ((ys x).getD t false)
  have hg := hgrowth x acc t ht.le
  omega

@[local fun_prop]
private theorem cpt_setOpenedB2Word {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j k : γ → ℕ} {es ys as : γ → List Bool} {h : γ → HComAndWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (hes : ComputableInPolyTime es eg encBits) (hys : ComputableInPolyTime ys eg encBits)
    (has : ComputableInPolyTime as eg encBits) (hk : ComputableInPolyTime k eg encUnary)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime
      (fun x => setOpenedB2Word (c x) (κ x) (mId x) (j x) (es x) (ys x) (as x) (k x) (h x))
      eg encHComAndWordState := by
  have hkb := ComputableInPolyTime.unary_to_binary.comp hk
  exact cpt_b2_fold (off := 40) (es := es) (ys := ys) hc hκ hm hj hk hh (fun _ => by realize_ppt)
    fun x acc t _ => length_encHComAndWordState_setBankOpened_le acc 1 _ _

@[local fun_prop]
private theorem cpt_openB2Word {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j k : γ → ℕ} {es ys : γ → List Bool} {h : γ → HComAndWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (hes : ComputableInPolyTime es eg encBits) (hys : ComputableInPolyTime ys eg encBits)
    (hk : ComputableInPolyTime k eg encUnary)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime
      (fun x => openB2Word (c x) (κ x) (mId x) (j x) (es x) (ys x) (k x) (h x))
      eg encHComAndWordState := by
  have hkb := ComputableInPolyTime.unary_to_binary.comp hk
  refine cpt_b2_fold (off := 352) (es := es) (ys := ys) hc hκ hm hj hk hh (fun _ => by realize_ppt)
    fun x acc t _ => ?_
  let ids := linB2 (c x) (κ x) (mId x) (j x) t ((es x).getD t false) ((ys x).getD t false)
  have hq : (hcomAndPartyPort.query ((1 : Fin 2), .openLin ids)).length ≤
      (encList encNat ids).length + 5 := by
    change (encProd (encFinEnum (Fin 2)) encHComAndInput ((1 : Fin 2), .openLin ids)).length ≤ _
    rw [length_encProd, encHComAndInput_apply]
    enc_len [encFinEnum_fin_apply, encHComAndInput_toSum]
  have hs := length_encHComAndWordState_stepInput_le ((1 : Fin 2), .openLin ids) acc
  dsimp only [ids] at hq hs
  omega

/-! ### Check-loop folds and outcomes -/

private theorem checkLoopRes_encLen (r : CheckLoopRes) :
    (encCheckLoopRes r).length = match r with
      | .waiting => 1
      | .passed ys => ys.length + 2
      | .failed => 2 := by
  cases r <;> rw [encCheckLoopRes_apply] <;> enc_len [encCheckLoopRes_toSum, encUnit_apply]

private theorem honestCheckRes_encLen (r : HonestCheckRes) :
    (encHonestCheckRes r).length = match r with
      | .waiting => 1
      | .passed ys as => 2 * ys.length + as.length + 3
      | .failed => 2 := by
  cases r <;> rw [encHonestCheckRes_apply] <;> enc_len [encHonestCheckRes_toSum, encUnit_apply]

@[local fun_prop]
private theorem cpt_checkRecvStep {γ : Type} {eg : γ ↪ List Bool}
    {acc : γ → CheckLoopRes} {py pa : γ → OpenPoll} {vN v0 e ch : γ → Bool}
    (hacc : ComputableInPolyTime acc eg encCheckLoopRes)
    (hpy : ComputableInPolyTime py eg encOpenPoll) (hpa : ComputableInPolyTime pa eg encOpenPoll)
    (hvN : ComputableInPolyTime vN eg encBool) (hv0 : ComputableInPolyTime v0 eg encBool)
    (he : ComputableInPolyTime e eg encBool) (hch : ComputableInPolyTime ch eg encBool) :
    ComputableInPolyTime
      (fun x => checkRecvStep (acc x) (py x) (pa x) (vN x) (v0 x) (e x) (ch x))
      eg encCheckLoopRes := by
  refine ComputableInPolyTime.finite_cases (tagEncoding := encProd encOpenPoll encOpenPoll)
    (tag := fun x => (py x, pa x))
    (branch := fun q x => checkRecvStep (acc x) q.1 q.2 (vN x) (v0 x) (e x) (ch x))
    (hpy.prod hpa) fun ⟨q1, q2⟩ => ?_
  have hPass : ComputableInPolyTime
      (fun p : γ × List Bool =>
        checkRecvStep (.passed p.2) q1 q2 (vN p.1) (v0 p.1) (e p.1) (ch p.1))
      (encProd eg encBits) encCheckLoopRes := by
    cases q1 <;> cases q2 <;> dsimp only [checkRecvStep] <;> realize_ppt
  exact ((encCheckLoopRes_elim_polyTime (encP := eg)
    (g0 := fun _ : γ × Unit => CheckLoopRes.waiting)
    (g1 := fun p : γ × List Bool =>
      checkRecvStep (.passed p.2) q1 q2 (vN p.1) (v0 p.1) (e p.1) (ch p.1))
    (g2 := fun _ : γ × Unit => CheckLoopRes.failed)
    (.const CheckLoopRes.waiting) hPass (.const CheckLoopRes.failed)).comp
    (ComputableInPolyTime.id'.prod hacc)).of_enc_eq fun x => by
      dsimp only [Function.comp_apply]
      cases acc x <;> rfl

@[local fun_prop]
private theorem cpt_checkRecvWord {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j shift k : γ → ℕ} {es vs : γ → List Bool} {ch : γ → Bool}
    {h : γ → HComAndWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (hsh : ComputableInPolyTime shift eg encUnary)
    (hes : ComputableInPolyTime es eg encBits) (hvs : ComputableInPolyTime vs eg encBits)
    (hch : ComputableInPolyTime ch eg encBool) (hk : ComputableInPolyTime k eg encUnary)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime
      (fun x => checkRecvWord (c x) (κ x) (mId x) (j x) (shift x) (es x) (vs x) (ch x) (k x) (h x))
      eg encCheckLoopRes := by
  have hshb := ComputableInPolyTime.unary_to_binary.comp hsh
  refine cpt_range_foldl_growth hk (.const (CheckLoopRes.passed [])) (fun _ => by realize_ppt)
    (.const 1) fun x acc t _ => ?_
  rw [checkLoopRes_encLen, checkLoopRes_encLen]
  cases acc with
    | waiting | failed => simp [checkRecvStep]
    | passed ys =>
      dsimp only [checkRecvStep]
      generalize classifyOpen ((h x).stepInput 1 (.queryOpen
        (linYShift (c x) (κ x) (mId x) (j x) (shift x) t ((es x).getD t false)))).1 = py
      generalize classifyOpen ((h x).stepInput 1 (.queryOpen
        (linAShift (c x) (κ x) (mId x) (j x) (shift x) t ((es x).getD t false)))).1 = pa
      cases py <;> cases pa <;> dsimp only <;>
        try (split_ifs <;> simp only [List.length_append, List.length_singleton])
      all_goals omega

@[local fun_prop]
private theorem cpt_checkRecvHonestStep {γ : Type} {eg : γ ↪ List Bool}
    {acc : γ → HonestCheckRes} {py pa : γ → OpenPoll}
    (hacc : ComputableInPolyTime acc eg encHonestCheckRes)
    (hpy : ComputableInPolyTime py eg encOpenPoll) (hpa : ComputableInPolyTime pa eg encOpenPoll) :
    ComputableInPolyTime (fun x => checkRecvHonestStep (acc x) (py x) (pa x))
      eg encHonestCheckRes := by
  refine ComputableInPolyTime.finite_cases (tagEncoding := encProd encOpenPoll encOpenPoll)
    (tag := fun x => (py x, pa x))
    (branch := fun q x => checkRecvHonestStep (acc x) q.1 q.2)
    (hpy.prod hpa) fun ⟨q1, q2⟩ => ?_
  have hPass : ComputableInPolyTime
      (fun p : Unit × (List Bool × List Bool) =>
        checkRecvHonestStep (.passed p.2.1 p.2.2) q1 q2)
      (encProd encUnit (encProd encBits encBits)) encHonestCheckRes := by
    cases q1 <;> cases q2 <;> dsimp only [checkRecvHonestStep] <;> realize_ppt
  exact ((encHonestCheckRes_elim_polyTime (encP := encUnit)
    (g0 := fun _ : Unit × Unit => HonestCheckRes.waiting)
    (g1 := fun p : Unit × (List Bool × List Bool) =>
      checkRecvHonestStep (.passed p.2.1 p.2.2) q1 q2)
    (g2 := fun _ : Unit × Unit => HonestCheckRes.failed)
    (.const HonestCheckRes.waiting) hPass (.const HonestCheckRes.failed)).comp
    ((ComputableInPolyTime.const ()).prod hacc)).of_enc_eq fun x => by
      dsimp only [Function.comp_apply]
      cases acc x <;> rfl

@[local fun_prop]
private theorem cpt_checkRecvHonestWord {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j shift k : γ → ℕ} {es : γ → List Bool} {h : γ → HComAndWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (hsh : ComputableInPolyTime shift eg encNat)
    (hes : ComputableInPolyTime es eg encBits) (hk : ComputableInPolyTime k eg encUnary)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime
      (fun x => checkRecvHonestWord (c x) (κ x) (mId x) (j x) (shift x) (es x) (k x) (h x))
      eg encHonestCheckRes := by
  refine cpt_range_foldl_growth hk (.const (HonestCheckRes.passed [] [])) (fun _ => by realize_ppt)
    (.const 3) fun x acc t _ => ?_
  rw [honestCheckRes_encLen, honestCheckRes_encLen]
  cases acc with
    | waiting | failed => simp [checkRecvHonestStep]
    | passed ys as =>
      dsimp only [checkRecvHonestStep]
      generalize classifyOpen ((h x).stepInput 1 (.queryOpen
        (linYShift (c x) (κ x) (mId x) (j x) (shift x) t ((es x).getD t false)))).1 = py
      generalize classifyOpen ((h x).stepInput 1 (.queryOpen
        (linAShift (c x) (κ x) (mId x) (j x) (shift x) t ((es x).getD t false)))).1 = pa
      cases py <;> cases pa <;> simp
      omega

@[local fun_prop]
private theorem cpt_verifyB2Step {γ : Type} {eg : γ ↪ List Bool}
    {acc : γ → CheckLoopRes} {pb : γ → OpenPoll} {a : γ → Bool}
    (hacc : ComputableInPolyTime acc eg encCheckLoopRes)
    (hpb : ComputableInPolyTime pb eg encOpenPoll) (ha : ComputableInPolyTime a eg encBool) :
    ComputableInPolyTime (fun x => verifyB2Step (acc x) (pb x) (a x)) eg encCheckLoopRes := by
  have hfin : ComputableInPolyTime
      (fun p : (OpenPoll × OpenPoll) × Bool =>
        match p.1.1 with
        | .waiting => CheckLoopRes.waiting
        | .aborted => CheckLoopRes.failed
        | .opened _ => verifyB2Step (.passed []) p.1.2 p.2)
      (encProd (encProd encOpenPoll encOpenPoll) encBool) encCheckLoopRes := .of_finite _
  have harg : ComputableInPolyTime (fun x => ((checkLoopToPoll (acc x), pb x), a x)) eg
      (encProd (encProd encOpenPoll encOpenPoll) encBool) := by realize_ppt
  exact (hfin.comp harg).of_enc_eq fun x => by
    dsimp only [Function.comp_apply]
    cases acc x <;> rfl

/-- `verifyB2SimWord` in composed form. -/
@[local fun_prop]
theorem cpt_verifyB2SimWord {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j k : γ → ℕ} {tr : γ → ChalTriple} {h : γ → HComAndWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (htr : ComputableInPolyTime tr eg encChalTriple) (hk : ComputableInPolyTime k eg encUnary)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime
      (fun x => verifyB2SimWord (c x) (κ x) (mId x) (j x) (tr x) (k x) (h x))
      eg encCheckLoopRes := by
  refine cpt_range_foldl_growth hk (.const (CheckLoopRes.passed [])) (fun _ => by realize_ppt)
    (.const 1) fun x acc t _ => ?_
  rw [checkLoopRes_encLen, checkLoopRes_encLen]
  cases acc with
    | waiting | failed => simp [verifyB2Step]
    | passed ys =>
      cases classifyOpen ((h x).stepInput 0 (.queryOpen
        (linB2 (c x) (κ x) (mId x) (j x) t
          ((tr x).es.getD t false) ((tr x).ys.getD t false)))).1 <;>
        dsimp only [verifyB2Step] <;> try (split_ifs <;> simp)
      all_goals omega

/-- `check1Outcome` in composed form for a fixed corruption set `C`. -/
@[local fun_prop]
theorem cpt_check1Outcome (C : Finset (Fin 2)) {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j : γ → ℕ} {ch : γ → Bool} {vs es : γ → List Bool} {h : γ → HComAndWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (hch : ComputableInPolyTime ch eg encBool) (hvs : ComputableInPolyTime vs eg encBits)
    (hes : ComputableInPolyTime es eg encBits)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime
      (fun x => check1Outcome (c x) (κ x) C (mId x) (j x) (ch x) (vs x) (es x) (h x))
      eg encOpenPoll := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · have hcr := cpt_checkRecvWord hc hκ hm hj (.const 0) hes hvs hch (cpt_mulCheckReps_u hκ) hh
    exact (cpt_checkLoopToPoll hcr).of_enc_eq fun x => congrArg _ (by
      simp only [check1Outcome, h0, ↓reduceIte, checkLoopToPoll]
      cases checkRecvWord (c x) (κ x) (mId x) (j x) 0 (es x) (vs x) (ch x)
        (mulCheckReps (κ x)) (h x) <;> rfl)
  · have hcr := cpt_checkRecvHonestWord hc hκ hm hj (.const 0) hes (cpt_mulCheckReps_u hκ) hh
    have helim := encHonestCheckRes_elim_polyTime (encP := encUnit) (encE := encOpenPoll)
      (g0 := fun _ : Unit × Unit => OpenPoll.waiting)
      (g1 := fun _ : Unit × (List Bool × List Bool) => OpenPoll.opened true)
      (g2 := fun _ : Unit × Unit => OpenPoll.aborted)
      (.const _) (.const _) (.const _)
    have hto : ComputableInPolyTime
        (fun r : HonestCheckRes => match r with
          | .waiting => OpenPoll.waiting | .passed _ _ => .opened true | .failed => .aborted)
        encHonestCheckRes encOpenPoll :=
      (helim.comp (by realize_ppt : ComputableInPolyTime (fun r : HonestCheckRes => ((), r))
        encHonestCheckRes _)).of_enc_eq fun r => by cases r <;> rfl
    exact (hto.comp hcr).of_enc_eq fun x => congrArg _ (by
      simp only [check1Outcome, h0, ↓reduceIte, Function.comp_apply]
      cases checkRecvHonestWord (c x) (κ x) (mId x) (j x) 0 (es x)
        (mulCheckReps (κ x)) (h x) <;> rfl)

/-- `check2Outcome` in composed form for a fixed corruption set `C`. -/
@[local fun_prop]
theorem cpt_check2Outcome (C : Finset (Fin 2)) {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j : γ → ℕ} {ch : γ → Bool} {vs es : γ → List Bool} {h : γ → HComAndWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (hch : ComputableInPolyTime ch eg encBool) (hvs : ComputableInPolyTime vs eg encBits)
    (hes : ComputableInPolyTime es eg encBits)
    (hh : ComputableInPolyTime h eg encHComAndWordState) :
    ComputableInPolyTime
      (fun x => check2Outcome (c x) (κ x) C (mId x) (j x) (ch x) (vs x) (es x) (h x))
      eg (encProd encOpenPoll encHComAndWordState) := by
  have hKu := cpt_mulCheckReps_u hκ
  by_cases h0 : (0 : Fin 2) ∈ C
  · have hcr := cpt_checkRecvWord hc hκ hm hj hKu hes hvs hch hKu hh
    exact ((encCheckLoopRes_elim_polyTime
      (g0 := fun p : γ × Unit => (OpenPoll.waiting, h p.1))
      (g1 := fun p : γ × List Bool =>
        (OpenPoll.opened true,
          openB2Word (c p.1) (κ p.1) (mId p.1) (j p.1) (es p.1) p.2
            (mulCheckReps (κ p.1)) (h p.1)))
      (g2 := fun p : γ × Unit => (OpenPoll.aborted, h p.1))
      (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
      (ComputableInPolyTime.id'.prod hcr)).of_enc_eq fun x => congrArg _ (by
        simp only [check2Outcome, h0, ↓reduceIte, Function.comp_apply]
        cases checkRecvWord (c x) (κ x) (mId x) (j x) (mulCheckReps (κ x))
          (es x) (vs x) (ch x) (mulCheckReps (κ x)) (h x) <;> rfl)
  · have hcr := cpt_checkRecvHonestWord hc hκ hm hj (cpt_mulCheckReps_b hκ) hes hKu hh
    exact ((encHonestCheckRes_elim_polyTime
      (g0 := fun p : γ × Unit => (OpenPoll.waiting, h p.1))
      (g1 := fun p : γ × (List Bool × List Bool) =>
        (OpenPoll.opened true,
          setOpenedB2Word (c p.1) (κ p.1) (mId p.1) (j p.1) (es p.1) p.2.1 p.2.2
            (mulCheckReps (κ p.1)) (h p.1)))
      (g2 := fun p : γ × Unit => (OpenPoll.aborted, h p.1))
      (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
      (ComputableInPolyTime.id'.prod hcr)).of_enc_eq fun x => congrArg _ (by
        simp only [check2Outcome, h0, ↓reduceIte, Function.comp_apply]
        cases checkRecvHonestWord (c x) (κ x) (mId x) (j x) (mulCheckReps (κ x))
          (es x) (mulCheckReps (κ x)) (h x) <;> rfl)

/-! ### `MulOTWordState`, `populateP1ChoicesWord`, `sub1LazyGuard`, and `simStartOT0Pure` -/

/-- `MulOTWordState.recvOut` in composed form (unary width `L`). -/
@[local fun_prop]
theorem cpt_ot_recvOut {γ : Type} {eg : γ ↪ List Bool}
    {L : γ → ℕ} {ot : γ → MulOTWordState} {sid : γ → MulOTSID}
    (hL : ComputableInPolyTime L eg encUnary)
    (hot : ComputableInPolyTime ot eg encMulOTWordState)
    (hsid : ComputableInPolyTime sid eg encMulOTSID) :
    ComputableInPolyTime (fun x => (ot x).recvOut (L x) (sid x))
      eg (encSilentOption encOTBitsOutput) := by
  have hSomeB : ComputableInPolyTime (Option.some : List Bool → Option (List Bool))
      encBits (encSilentOption encBits) := by realize_ppt
  have hSomeO : ComputableInPolyTime
      (Option.some : OTOutput (List Bool) → Option (OTOutput (List Bool)))
      encOTBitsOutput (encSilentOption encOTBitsOutput) := by realize_ppt
  have hDel : ComputableInPolyTime (fun bs : List Bool => OTOutput.delivered bs)
      encBits encOTBitsOutput :=
    (ComputableInPolyTime.of_eq (f := (otOutputEquiv (List Bool)).symm)
      (encIn := encSilentOption encBits) (encOut := encOTBitsOutput)
      (fun o => by simp [encOTBitsOutput])).comp hSomeB
  have hInner : ComputableInPolyTime (fun x =>
      ((ot x).msgs.lookup (sid x)).elim (none : Option (OTOutput (List Bool))) fun msgs =>
        ((ot x).choice.lookup (sid x)).elim none fun b =>
          some (OTOutput.delivered (Cslib.BitString.listRow (L x) 0 (msgs.select b))))
      eg (encSilentOption encOTBitsOutput) := by
    refine ComputableInPolyTime.optionElimWithInput (by realize_ppt) (.const none) ?_
    refine ComputableInPolyTime.optionElimWithInput (by realize_ppt) (.const none) ?_
    have hrow : ComputableInPolyTime
        (fun q : (γ × OTMessages (List Bool)) × Bool =>
          Cslib.BitString.listRow (L q.1.1) 0 (q.1.2.select q.2))
        (encProd (encProd eg encOTBitsMsgs) encBool) encBits :=
      ComputableInPolyTime.bitsRowWithInput
        (hL.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))) (.const 0) (by realize_ppt)
    exact hSomeO.comp (hDel.comp hrow)
  have hAb : ComputableInPolyTime (fun x => (ot x).abort.contains (sid x)) eg encBool := by
    realize_ppt
  have hDl : ComputableInPolyTime (fun x => (ot x).deliv.contains (sid x)) eg encBool := by
    realize_ppt
  exact (ComputableInPolyTime.ite hAb (.const (some OTOutput.aborted))
    (ComputableInPolyTime.ite hDl hInner (.const none))).of_enc_eq fun x =>
      congrArg _ (by
        dsimp only [MulOTWordState.recvOut]
        cases (ot x).msgs.lookup (sid x) <;> cases (ot x).choice.lookup (sid x) <;> rfl)

/-- `MulOTWordState.stepIn` in composed form (unary width `L`). -/
@[local fun_prop]
theorem cpt_ot_stepIn {γ : Type} {eg : γ ↪ List Bool}
    {L : γ → ℕ} {eagerNorm : γ → Bool} {i : γ → Fin 2}
    {req : γ → SubSessionInput MulOTSID (OTInput (List Bool))} {ot : γ → MulOTWordState}
    (hL : ComputableInPolyTime L eg encUnary)
    (he : ComputableInPolyTime eagerNorm eg encBool)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2)))
    (hreq : ComputableInPolyTime req eg
      (encSubSessionInput MulOTSID (OTInput (List Bool)) encMulOTSID encOTBitsInput))
    (hot : ComputableInPolyTime ot eg encMulOTWordState) :
    ComputableInPolyTime (fun x => (ot x).stepIn (L x) (eagerNorm x) (i x) (req x))
      eg (encProd (encSilentOption encOTBitsOutput) encMulOTWordState) := by
  let eOut := encProd (encSilentOption encOTBitsOutput) encMulOTWordState
  have hInEq : ComputableInPolyTime (otInputEquiv (List Bool)) encOTBitsInput
      (encSum encOTBitsMsgs (encSilentOption encBool)) := .of_eq fun _ => rfl
  let fSend (x : γ) (m : OTMessages (List Bool)) :
      Option (OTOutput (List Bool)) × MulOTWordState :=
    if decide (i x = 0) && ((ot x).msgs.lookup (req x).ssid).isNone then
      let msgs' := if eagerNorm x then fitOTMessages (L x) m else m
      (none, { ot x with msgs := ((req x).ssid, msgs') :: (ot x).msgs })
    else (none, ot x)
  let fRest (x : γ) (ob : Option Bool) : Option (OTOutput (List Bool)) × MulOTWordState :=
    match ob with
    | some b =>
      if !decide (i x = 0) && ((ot x).choice.lookup (req x).ssid).isNone then
        (none, { ot x with choice := ((req x).ssid, b) :: (ot x).choice })
      else (none, ot x)
    | none =>
      if !decide (i x = 0) then ((ot x).recvOut (L x) (req x).ssid, ot x)
      else (none, ot x)
  have hSend : ComputableInPolyTime (fun p : γ × OTMessages (List Bool) => fSend p.1 p.2)
      (encProd eg encOTBitsMsgs) eOut := by
    dsimp only [fSend]
    realize_ppt
  have hRest : ComputableInPolyTime (fun p : γ × Option Bool => fRest p.1 p.2)
      (encProd eg (encSilentOption encBool)) eOut := by
    refine ComputableInPolyTime.finite_cases (tagEncoding := encSilentOption encBool)
      (tag := Prod.snd) (branch := fun ob p => fRest p.1 ob) (.snd _ _) fun ob => ?_
    cases ob <;> dsimp only [fRest] <;> realize_ppt
  have hSum := ComputableInPolyTime.sumElimSnd (left := fSend) (right := fRest) hSend hRest
  have hInp : ComputableInPolyTime (fun x => (req x).input) eg encOTBitsInput := by realize_ppt
  have harg : ComputableInPolyTime (fun x => (x, otInputEquiv (List Bool) (req x).input))
      eg (encProd eg (encSum encOTBitsMsgs (encSilentOption encBool))) :=
    ComputableInPolyTime.id'.prod (hInEq.comp hInp)
  exact (hSum.comp harg).of_enc_eq fun x => congrArg eOut (by
    dsimp only [MulOTWordState.stepIn, Function.comp_apply, fSend, fRest]
    rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) (i x) with h0 | h1
    · rw [h0]
      cases (req x).input <;> rfl
    · rw [h1]
      cases (req x).input <;> rfl)

/-- `MulOTWordState.stepBack` in composed form. -/
@[local fun_prop]
theorem cpt_ot_stepBack {γ : Type} {eg : γ ↪ List Bool}
    {q : γ → SubSessionBackdoor MulOTSID OTBackdoor} {ot : γ → MulOTWordState}
    (hq : ComputableInPolyTime q eg mulOTBackPort.query)
    (hot : ComputableInPolyTime ot eg encMulOTWordState) :
    ComputableInPolyTime (fun x => (ot x).stepBack (q x))
      eg (encProd mulOTBackPort.reply encMulOTWordState) := by
  have hq' : ComputableInPolyTime q eg
      (encSubSessionBackdoor MulOTSID OTBackdoor encMulOTSID fotBoolBackPort.query) := hq
  have hSomeS : ComputableInPolyTime (Option.some : OTStatus → Option OTStatus)
      encOTStatus (encSilentOption encOTStatus) := by realize_ppt
  have hStat : ComputableInPolyTime (fun st : OTStatus => OTBackdoorReply.status st)
      encOTStatus fotBoolBackPort.reply :=
    (ComputableInPolyTime.of_eq (f := otBackdoorReplyEquiv.symm)
      (encIn := encSilentOption encOTStatus) (encOut := fotBoolBackPort.reply)
      (fun o => by cases o <;> rfl)).comp hSomeS
  have hcmd : ComputableInPolyTime (fun x => (q x).query) eg fotBoolBackPort.query := by
    realize_ppt
  let fBack (cmd : OTBackdoor) (x : γ) : OTBackdoorReply × MulOTWordState :=
    match cmd with
    | .query => (.status ((ot x).statusOf (q x).ssid), ot x)
    | .deliver =>
      if ((ot x).msgs.lookup (q x).ssid).isSome && ((ot x).choice.lookup (q x).ssid).isSome &&
          !(ot x).abort.contains (q x).ssid then
        (.ack, { ot x with deliv := (q x).ssid :: (ot x).deliv })
      else (.ack, ot x)
    | .abort =>
      if !(ot x).deliv.contains (q x).ssid then
        (.ack, { ot x with abort := (q x).ssid :: (ot x).abort })
      else (.ack, ot x)
  refine (ComputableInPolyTime.finite_cases (tagEncoding := fotBoolBackPort.query)
    (tag := fun x => (q x).query) (branch := fBack) hcmd fun cmd => ?_).of_enc_eq fun x => by
    dsimp only [MulOTWordState.stepBack, fBack]
    cases (q x).query <;> rfl
  change ComputableInPolyTime (fBack cmd) eg (encProd fotBoolBackPort.reply encMulOTWordState)
  cases cmd with
  | query =>
    have hSt : ComputableInPolyTime (fun x => (ot x).statusOf (q x).ssid) eg encOTStatus := by
      realize_ppt [MulOTWordState.statusOf]
    exact (hStat.comp hSt).prod hot
  | deliver =>
    have hc : ComputableInPolyTime (fun x =>
        ((ot x).msgs.lookup (q x).ssid).isSome && ((ot x).choice.lookup (q x).ssid).isSome &&
          !(ot x).abort.contains (q x).ssid) eg encBool := by realize_ppt
    exact ComputableInPolyTime.ite hc
      ((ComputableInPolyTime.const OTBackdoorReply.ack).prod (by realize_ppt))
      ((ComputableInPolyTime.const OTBackdoorReply.ack).prod hot)
  | abort =>
    have hc : ComputableInPolyTime (fun x => !(ot x).deliv.contains (q x).ssid) eg encBool := by
      realize_ppt
    exact ComputableInPolyTime.ite hc
      ((ComputableInPolyTime.const OTBackdoorReply.ack).prod (by realize_ppt))
      ((ComputableInPolyTime.const OTBackdoorReply.ack).prod hot)

/-- `populateP1ChoicesWord` in composed form. -/
@[local fun_prop]
theorem cpt_populateP1ChoicesWord {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId k : γ → ℕ} {sp : γ → MulSpec} {cs : γ → List Bool} {ot : γ → MulOTWordState}
    {st : γ → MulP1SimWord × HComAndWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hsp : ComputableInPolyTime sp eg encMulSpec)
    (hcs : ComputableInPolyTime cs eg encBits)
    (hot : ComputableInPolyTime ot eg encMulOTWordState)
    (hk : ComputableInPolyTime k eg encUnary)
    (hst : ComputableInPolyTime st eg (encProd encMulP1SimWord encHComAndWordState)) :
    ComputableInPolyTime
      (fun x => populateP1ChoicesWord (c x) (κ x) (mId x) (sp x) (cs x) (ot x) (k x) (st x))
      eg (encProd encMulP1SimWord encHComAndWordState) := by
  have hkb := ComputableInPolyTime.unary_to_binary.comp hk
  have hLu := cpt_mulOTLen_u hκ
  have hLb := cpt_mulOTLen_b hκ
  have htop : ComputableInPolyTime
      (fun x => slotRecvV (c x) (κ x) (mId x) (k x) (mulOTLen (κ x))) eg encNat := by
    realize_ppt
  have hLpoly : PolyBounded (fun x => (eg x).length) (fun x => mulOTLen (κ x)) := by
    simpa only [encUnary_apply, List.length_replicate] using hLu.polyBounded_length
  let g (x : γ) : ℕ :=
    64 * (encNat (mId x)).length + 32 * (encNat (k x)).length + 8 * mulOTLen (κ x) + 64 +
      (mulOTLen (κ x) + 1) *
        (32 * (encNat (slotRecvV (c x) (κ x) (mId x) (k x) (mulOTLen (κ x)))).length + 40)
  have hg : PolyBounded (fun x => (eg x).length) g := by
    dsimp only [g]
    growth_poly [hm.polyBounded_length, hkb.polyBounded_length, hLpoly, htop.polyBounded_length]
  refine cpt_range_foldl_growth hk hst (fun _ => by realize_ppt [populateP1Step]) hg
    fun x acc j hj => ?_
  have hjk : j ≤ k x := hj.le
  have hmul : j * (2 * mulOTLen (κ x)) ≤ k x * (2 * mulOTLen (κ x)) :=
    Nat.mul_le_mul_right _ hjk
  have hjL := length_encNat_mono hjk
  let B := (encNat (slotRecvV (c x) (κ x) (mId x) (k x) (mulOTLen (κ x)))).length
  have hC := length_encNat_mono (show slotChoiceC (c x) (κ x) (mId x) j ≤
      slotRecvV (c x) (κ x) (mId x) (k x) (mulOTLen (κ x)) by
    dsimp only [slotChoiceC, slotRecvV]; omega)
  have h1 : ∀ vs : List Bool,
      (encHComAndWordState (setBitsRangeWord 1 (slotRecvV (c x) (κ x) (mId x) j 0) vs
        (mulOTLen (κ x)) (acc.2.setBankBit 1 (slotChoiceC (c x) (κ x) (mId x) j)
          ((cs x).getD j false)))).length ≤
        (encHComAndWordState acc.2).length + (mulOTLen (κ x) + 1) * (32 * B + 40) := fun vs => by
    have hs1 := length_encHComAndWordState_setBankBit_le acc.2 1 (slotChoiceC (c x) (κ x) (mId x) j)
      ((cs x).getD j false)
    have hset := Cslib.ForMathlib.List.foldl_range_growth (fun s => (encHComAndWordState s).length)
      (fun a t => a.setBankBit 1 (slotRecvV (c x) (κ x) (mId x) j 0 + t) (vs.getD t false))
      (k := mulOTLen (κ x)) (d := 32 * B + 40) (fun a t ht =>
        (length_encHComAndWordState_setBankBit_le a 1 _ _).trans <| by
          have := length_encNat_mono (show slotRecvV (c x) (κ x) (mId x) j 0 + t ≤
            slotRecvV (c x) (κ x) (mId x) (k x) (mulOTLen (κ x)) by dsimp only [slotRecvV]; omega)
          omega)
      (acc.2.setBankBit 1 (slotChoiceC (c x) (κ x) (mId x) j) ((cs x).getD j false))
    dsimp only [setBitsRangeWord] at hset ⊢
    rw [Nat.succ_mul]
    omega
  dsimp only [populateP1Step, g, B] at *
  cases (ot x).msgs.lookup ⟨sp x, mId x, j⟩ with
  | some msgs =>
    have hL := h1 (List.ofFn (BitString.ofList (mulOTLen (κ x))
      (msgs.select ((cs x).getD j false))))
    dsimp only
    rw [fitOTMessages_select]
    enc_len [encMulP1SimWord_apply, List.length_ofFn]
  | none =>
    have hL := h1 (List.replicate (mulOTLen (κ x)) false)
    enc_len [encMulP1SimWord_apply]

/-- `sub1LazyGuard` in composed form for a fixed corruption set `C`. -/
@[local fun_prop]
theorem cpt_sub1LazyGuard (C : Finset (Fin 2)) {γ : Type} {eg : γ ↪ List Bool}
    {c κ : γ → ℕ} {sid : γ → MulOTSID} {s : γ → HComMulSimWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hsid : ComputableInPolyTime sid eg encMulOTSID)
    (hs : ComputableInPolyTime s eg encHComMulSimWordState) :
    ComputableInPolyTime (fun x => sub1LazyGuard (c x) (κ x) C (sid x) (s x)) eg encBool := by
  have hKb := cpt_mulCheckReps_b hκ
  have h0 : ComputableInPolyTime (fun _ : γ => decide ((0 : Fin 2) ∉ C)) eg encBool := .const _
  have h1 : ComputableInPolyTime (fun _ : γ => decide ((1 : Fin 2) ∈ C)) eg encBool := .const _
  realize_ppt [sub1LazyGuard]

/-- `simStartOT0Pure` in composed form for a fixed corruption set `C`. -/
@[local fun_prop]
theorem cpt_simStartOT0Pure (C : Finset (Fin 2)) {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j : γ → ℕ} {s : γ → HComMulSimWordState}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (hs : ComputableInPolyTime s eg encHComMulSimWordState) :
    ComputableInPolyTime (fun x => simStartOT0Pure (c x) (κ x) C (mId x) (j x) (s x))
      eg encHComMulSimWordState := by
  have hInl : ComputableInPolyTime
      (Sum.inl : OTMessages (List Bool) → OTMessages (List Bool) ⊕ Option Bool)
      encOTBitsMsgs (encSum encOTBitsMsgs (encSilentOption encBool)) := by realize_ppt
  have hSend : ComputableInPolyTime (fun m : OTMessages (List Bool) => OTInput.send m)
      encOTBitsMsgs encOTBitsInput :=
    (ComputableInPolyTime.of_eq (f := (otInputEquiv (List Bool)).symm)
      (encIn := encSum encOTBitsMsgs (encSilentOption encBool)) (encOut := encOTBitsInput)
      (fun v => by simp [encOTBitsInput])).comp hInl
  have hKu := cpt_mulCheckReps_u hκ
  have h2Ku : ComputableInPolyTime (fun x => 2 * mulCheckReps (κ x)) eg encUnary :=
    (show ComputableInPolyTime (fun x => mulCheckReps (κ x) + mulCheckReps (κ x)) eg encUnary by
      realize_ppt).of_enc_eq fun x => congrArg encUnary (Nat.two_mul _)
  have hKb := cpt_mulCheckReps_b hκ
  have hLu := cpt_mulOTLen_u hκ
  have h0 : ComputableInPolyTime (fun _ : γ => decide ((0 : Fin 2) ∉ C)) eg encBool := .const _
  have hG : ComputableInPolyTime (fun x =>
      decide ((0 : Fin 2) ∉ C) && decide (mId x < c x) && decide (j x < mulCheckReps (κ x)) &&
        !(s x).p0.otStarted.contains (mId x, j x) && !(s x).p0.aborted.contains (mId x) &&
        ((s x).p0.rBit.lookup (mId x)).isSome) eg encBool := by realize_ppt
  have hMsgs : ComputableInPolyTime (fun p : γ × MulSpec =>
      (⟨List.replicate (mulOTLen (κ p.1)) false, List.replicate (mulOTLen (κ p.1)) false⟩ :
        OTMessages (List Bool))) (encProd eg encMulSpec) encOTBitsMsgs := by realize_ppt
  have hSendIn : ComputableInPolyTime (fun p : γ × MulSpec =>
      OTInput.send ⟨List.replicate (mulOTLen (κ p.1)) false,
        List.replicate (mulOTLen (κ p.1)) false⟩)
      (encProd eg encMulSpec) encOTBitsInput := hSend.comp hMsgs
  let fBody (x : γ) (sp : MulSpec) : HComMulSimWordState :=
    let zsU := List.replicate (mulOTLen (κ x)) false
    let h1 := commitZerosRangeWord 0 (slotMaskR (c x) (κ x) (mId x) (j x) 0)
      (2 * mulCheckReps (κ x)) (s x).hcom
    let h2 := commitZerosRangeWord 0 (slotMaskU (c x) (κ x) (mId x) (j x) 0)
      (mulOTLen (κ x)) h1
    let ot' := ((s x).ot.stepIn (mulOTLen (κ x)) true 0 ⟨⟨sp, mId x, j x⟩, .send ⟨zsU, zsU⟩⟩).2
    { s x with
      p0 := { (s x).p0 with otStarted := (mId x, j x) :: (s x).p0.otStarted }
      hcom := h2, ot := ot' }
  have hBody : ComputableInPolyTime (fun p : γ × MulSpec => fBody p.1 p.2)
      (encProd eg encMulSpec) encHComMulSimWordState := by
    dsimp only [fBody]
    realize_ppt
  have hReq : ComputableInPolyTime (fun x => (s x).p0.req)
      eg (encList (encProd encNat encMulSpec)) := by realize_ppt
  exact (ComputableInPolyTime.ite hG
    (ComputableInPolyTime.optionElimWithInput (body := fBody) (cpt_lookupMulReq hc hReq hm) hs
      hBody)
    hs).of_enc_eq fun x => congrArg _ (by
      dsimp only [simStartOT0Pure, fBody]
      cases lookupMulReq (c x) (s x).p0.req (mId x) <;> rfl)

/-- `OTInput.choose` is computable in polynomial time. -/
theorem cpt_otInput_choose (b : Bool) {γ : Type} {eg : γ ↪ List Bool} :
    ComputableInPolyTime (fun _ : γ => (OTInput.choose b : OTInput (List Bool)))
      eg encOTBitsInput :=
  .const _

end Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

end
