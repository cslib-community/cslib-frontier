/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.UniformBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Uniform Multi-Tree Layer-2 SPVOLE Hybrid Reductions

Certifies the three shared Layer-2 multi-tree SPVOLE reductions from
`CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/Basic.lean` (`svToLayer2OTRecvDist`,
`svToLayer2PPRFDist`, `svToLayer2OTSenderDist`) as uniform strict-PPT programs over any
`ExecSPVOLEFamily` and `RegularRingCode`
(`CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/UniformBase.lean`), and discharges the
`C.blocks n`-tree Layer-2 SPVOLE compression hybrids for any valid strict-PPT Layer-1 sampler
(reused by both Forward Silent-VOLE and Reverse-Gilboa Silent-VOLE):

* **Corrupted VOLE Sender (`multiTreeWordToOTRecvDist`, `multiTreeWordToPPRFAdv`,
  `multiTree_spvole_corruptSender_negligible_of_sampledOTRecvInd_prg`):** directly wraps
  `svToLayer2OTRecvDist` and `svToLayer2PPRFDist`, certifies them via `IsPPTOn` and
  `TwoStage.IsPPT`, and proves negligible distinguishing advantage across all `C.blocks n` trees
  from `BaseOTFamily.SampledOTRecvInd` and `PseudorandomGenerator F.generator F.genLen` via
  `Game.advantage_hybrid_interval_le`.
* **Corrupted VOLE Receiver (`multiTreeWordToOTSenderDist`,
  `multiTree_spvole_corruptReceiver_negligible_of_sampledOTSenderInd`):** directly wraps
  `svToLayer2OTSenderDist`, certifies it via `IsPPTOn`, and proves negligible distinguishing
  advantage across all `C.blocks n` trees from `BaseOTFamily.SampledOTSenderInd` via
  `Game.advantage_hybrid_interval_le`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.multiTreeWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.multiTreeWordToPPRFAdv`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.multiTreeWordToOTSenderDist`: uniform multi-tree
  Layer-2 reductions directly applying `svToLayer2OTRecvDist`, `svToLayer2PPRFDist`, and
  `svToLayer2OTSenderDist`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.isPPTOn_multiTreeWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.isPPT_multiTreeWordToPPRFAdv`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.isPPTOn_multiTreeWordToOTSenderDist`: uniform
  strict-PPT certificates for all three Layer-2 reductions.
* `ExecSPVOLEFamily.multiTree_spvole_corruptSender_negligible_of_sampledOTRecvInd_prg`,
  `ExecSPVOLEFamily.multiTree_spvole_corruptReceiver_negligible_of_sampledOTSenderInd`: shared
  Layer-2 multi-tree hybrid discharge steps for arbitrary valid strict-PPT Layer-1 samplers.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal Matrix NNReal

private structure WordSenderSlot where
  view : WordSPVOLESenderView
  w : List (List Bool)
  deriving DecidableEq

private enc_structure encWordSenderSlot : WordSenderSlot where
  view : encWordSPVOLESenderView, w : (encList encBits)

private structure WordRecvSlot where
  view : WordSPVOLEReceiverView
  v : List (List Bool)
  deriving DecidableEq

private enc_structure encWordRecvSlot : WordRecvSlot where
  view : encWordSPVOLEReceiverView, v : (encList encBits)

private structure MultiTreeOTCtx where
  param : ℕ
  aux : MultiTreeOTAux
  tr : List Bool
  chosen : List (List Bool)
  deriving DecidableEq

private enc_structure encMultiTreeOTCtx : MultiTreeOTCtx where
  param : encUnary, aux : encMultiTreeOTAux, tr : encBits, chosen : (encList encBits)

private structure SenderPPRFCtx where
  param : ℕ
  slot : ℕ
  layer1 : WordLayer1Out
  alphas : List (List Bool)
  chal : GGM.PuncturedChallenge
  deriving DecidableEq

private enc_structure encSenderPPRFCtx : SenderPPRFCtx where
  param : encUnary, slot : encUnary, layer1 : encWordLayer1Out,
  alphas : (encList encBits), chal : GGM.encPuncturedChallenge

namespace ExecSPVOLEFamily

/-! ## 1. Certified Uniform Multi-Tree Layer-2 Reductions -/

/-- Uniform corrupted-sender OT2-receiver reduction directly applying `svToLayer2OTRecvDist`. -/
@[expose] noncomputable def multiTreeWordToOTRecvDist (F : ExecSPVOLEFamily)
    (C : RegularRingCode F.R)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool)
    (n : ℕ) (chal : WordSampledOTRecvChal) : ProbComp Bool :=
  match (Decoder.option decMultiTreeOTAux).decode chal.aux with
  | none => pure false
  | some aux =>
    if hj : aux.slot < C.blocks n then
      let S := F.toSPVOLEFamily
      svToLayer2OTRecvDist (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) (F.otFam.simOTR n)
        (C.parityCheckMatrixAt n (F.d n)) (F.R.decodeElem n aux.layer1.delta)
        (fun i => BitString.ofList (F.d n) (aux.alphas.getD i.val []))
        (F.R.decodeVec n (C.blocks n) aux.layer1.uBase)
        (F.R.decodeVec n (C.blocks n) aux.layer1.vBase)
        (F.R.decodeVec n (C.blocks n) aux.layer1.wBase)
        (fun p => D n (aux.layer1.aux, F.R.encodeVOLECorr n p.1,
          List.ofFn fun i => S.encodeSenderView n (p.2 i)))
        ⟨aux.slot, hj⟩ (BitString.ofList n aux.rootSeed)
        (S.otFam.decodeMsgs n chal.chosen, chal.trR)
    else pure false

/-- Uniform two-stage selective PPRF adversary directly applying `svToLayer2PPRFDist`. -/
@[expose] noncomputable def multiTreeWordToPPRFAdv (F : ExecSPVOLEFamily)
    (C : RegularRingCode F.R) (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool)
    (n : ℕ) : TwoStage Unit (List Bool) GGM.PuncturedChallenge Bool Unit where
  choose _ := do
    let αStar ← BitString.sampleList (F.d n)
    return (αStar, ())
  guess _ ch := do
    let j? ← ProbComp.sampleUniformInterval (C.blocks n) n
    match j? with
    | none => pure false
    | some j =>
      if hj : j < C.blocks n then
        let S := F.toSPVOLEFamily
        let l1 ← wordLayer1 n
        let αs ← (List.range (C.blocks n)).mapM fun _ => BitString.sampleList (F.d n)
        let α := Function.update (fun i : Fin (C.blocks n) =>
          BitString.ofList (F.d n) (αs.getD i.val [])) ⟨j, hj⟩
          (BitString.ofList (F.d n) ch.key.puncturedPoint)
        svToLayer2PPRFDist (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) (F.otFam.simOTR n)
          (C.parityCheckMatrixAt n (F.d n)) (F.R.decodeElem n l1.delta) α
          (F.R.decodeVec n (C.blocks n) l1.uBase) (F.R.decodeVec n (C.blocks n) l1.vBase)
          (F.R.decodeVec n (C.blocks n) l1.wBase)
          (fun p => D n (l1.aux, F.R.encodeVOLECorr n p.1,
            List.ofFn fun i => S.encodeSenderView n (p.2 i)))
          ⟨j, hj⟩ (S.decodePuncturedKey n ch.key, BitString.ofList n ch.value)
      else pure false

/-- Uniform corrupted-receiver OT2-sender reduction directly applying `svToLayer2OTSenderDist`. -/
@[expose] noncomputable def multiTreeWordToOTSenderDist (F : ExecSPVOLEFamily)
    (C : RegularRingCode F.R)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool)
    (n : ℕ) (chal : WordSampledOTSenderChal) : ProbComp Bool :=
  match (Decoder.option decMultiTreeOTAux).decode chal.aux with
  | none => pure false
  | some aux =>
    if hj : aux.slot < C.blocks n then
      let S := F.toSPVOLEFamily
      svToLayer2OTSenderDist (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) (F.otFam.simOTS n)
        (C.parityCheckMatrixAt n (F.d n)) (F.R.decodeElem n aux.layer1.delta)
        (fun i => BitString.ofList (F.d n) (aux.alphas.getD i.val []))
        (F.R.decodeVec n (C.blocks n) aux.layer1.uBase)
        (F.R.decodeVec n (C.blocks n) aux.layer1.vBase)
        (F.R.decodeVec n (C.blocks n) aux.layer1.wBase)
        (fun p => D n (aux.layer1.aux, F.R.encodeVOLECorr n p.1,
          List.ofFn fun i => S.encodeReceiverView n (p.2 i)))
        ⟨aux.slot, hj⟩ (BitString.ofList n aux.rootSeed)
        (chal.trS, S.otFam.decodeMsgs n chal.chosen)
    else pure false

/-! ## 2. Word-Level Realizations, Agreement, and PPT Certificates -/

private noncomputable def wordSenderSimSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (Δ α uBase vBase : List Bool) : ProbComp WordSenderSlot := do
  let viewS ← F.toSPVOLEFamily.wordSimSPVOLESender n α uBase vBase
  return ⟨viewS, wordHonestShare F.toSPVOLEFamily true n Δ α uBase viewS.v⟩

private noncomputable def wordSenderRealSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α uBase vBase : List Bool) : ProbComp WordSenderSlot := do
  let out ← F.wordSpvoleExec n wBase α uBase vBase
  return ⟨out.senderView, out.w⟩

private def wordSenderOTChalSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α uBase vBase s : List Bool) (chosen : List (List Bool)) (trR : List Bool) :
    WordSenderSlot :=
  let S := F.toSPVOLEFamily; let sC := BitString.listRow n 0 s
  let αC := BitString.listRow (F.d n) 0 α; let wBC := BitString.listRow (F.R.bitLen n) 0 wBase
  let uBC := BitString.listRow (F.R.bitLen n) 0 uBase
  let vBC := BitString.listRow (F.R.bitLen n) 0 vBase; let w := S.wordTreeLeaves n sC
  let msgSum := F.R.wordSub n wBC (F.R.wordSum n w)
  let chC := F.otFam.toBaseOTFamily.wordCanonMsgs n chosen
  ⟨⟨αC, uBC, vBC, chC, trR, msgSum, S.wordSenderOut n vBC αC chC msgSum⟩, w⟩

private noncomputable def wordSenderPPRFChalSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase uBase vBase : List Bool) (ch : GGM.PuncturedChallenge) : ProbComp WordSenderSlot := do
  let S := F.toSPVOLEFamily; let αC := BitString.listRow (F.d n) 0 ch.key.puncturedPoint
  let pkC : GGM.PuncturedKeyWord := ⟨αC, F.otFam.toBaseOTFamily.wordCanonMsgs n ch.key.copath⟩
  let yC := BitString.listRow n 0 ch.value; let sibSums := S.wordSibSumsOfCopath n pkC
  let trOT ← F.otFam.wordSimOTR n (αC.map Bool.not) sibSums
  let wBC := BitString.listRow (F.R.bitLen n) 0 wBase
  let uBC := BitString.listRow (F.R.bitLen n) 0 uBase
  let vBC := BitString.listRow (F.R.bitLen n) 0 vBase
  let msgSum := F.R.wordSub n wBC (F.R.wordAdd n yC
    (F.R.wordSum n (S.wordPuncLeavesAt n pkC αC (F.R.wordZero n))))
  return ⟨⟨αC, uBC, vBC, sibSums, trOT, msgSum, S.wordSenderOut n vBC αC sibSums msgSum⟩,
    S.wordPuncLeavesAt n pkC αC yC⟩

private noncomputable def wordRecvSimSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (Δ α uBase wBase : List Bool) : ProbComp WordRecvSlot := do
  let viewR ← F.toSPVOLEFamily.wordSimSPVOLEReceiver n wBase
  return ⟨viewR, wordHonestShare F.toSPVOLEFamily false n Δ α uBase
    (F.toSPVOLEFamily.wordTreeLeaves n viewR.rootSeed)⟩

private noncomputable def wordRecvRealSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α uBase vBase : List Bool) : ProbComp WordRecvSlot := do
  let out ← F.wordSpvoleExec n wBase α uBase vBase
  return ⟨out.receiverView, out.v⟩

private def wordRecvOTChalSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α vBase s trS : List Bool) (chosen : List (List Bool)) : WordRecvSlot :=
  let S := F.toSPVOLEFamily; let sC := BitString.listRow n 0 s
  let αC := BitString.listRow (F.d n) 0 α; let wBC := BitString.listRow (F.R.bitLen n) 0 wBase
  let vBC := BitString.listRow (F.R.bitLen n) 0 vBase
  let msgSum := F.R.wordSub n wBC (F.R.wordSum n (S.wordTreeLeaves n sC))
  ⟨⟨sC, wBC, trS⟩, S.wordSenderOut n vBC αC (F.otFam.toBaseOTFamily.wordCanonMsgs n chosen) msgSum⟩

private def wordSenderPackCompress (F : ExecSPVOLEFamily) (C : RegularRingCode F.R) (n : ℕ)
    (l1 : WordLayer1Out) (αs : List (List Bool)) (slots : List WordSenderSlot) :
    List Bool × WordVOLECorr × List WordSPVOLESenderView :=
  (l1.aux, ⟨C.syndrome n αs l1.uBase, C.mulVecBlocks n (slots.map fun sl => sl.view.v),
    BitString.listRow (F.R.bitLen n) 0 l1.delta, C.mulVecBlocks n (slots.map fun sl => sl.w)⟩,
    slots.map fun sl => sl.view)

private def wordRecvPackCompress (F : ExecSPVOLEFamily) (C : RegularRingCode F.R) (n : ℕ)
    (l1 : WordLayer1Out) (αs : List (List Bool)) (slots : List WordRecvSlot) :
    List Bool × WordVOLECorr × List WordSPVOLEReceiverView :=
  (l1.aux, ⟨C.syndrome n αs l1.uBase, C.mulVecBlocks n (slots.map fun sl => sl.v),
    BitString.listRow (F.R.bitLen n) 0 l1.delta,
    C.mulVecBlocks n (slots.map fun sl => F.toSPVOLEFamily.wordTreeLeaves n sl.view.rootSeed)⟩,
    slots.map fun sl => sl.view)

private noncomputable def wordSenderOTSlot (F : ExecSPVOLEFamily) (c : MultiTreeOTCtx)
    (i : ℕ) : ProbComp WordSenderSlot :=
  let αi := c.aux.alphas.getD i []; let ui := c.aux.layer1.uBase.getD i []
  let vi := c.aux.layer1.vBase.getD i []; let wi := c.aux.layer1.wBase.getD i []
  if i < c.aux.slot then wordSenderSimSlot F c.param c.aux.layer1.delta αi ui vi
  else if i = c.aux.slot then
    pure (wordSenderOTChalSlot F c.param wi αi ui vi c.aux.rootSeed c.chosen c.tr)
  else wordSenderRealSlot F c.param wi αi ui vi

private noncomputable def wordSenderPPRFSlot (F : ExecSPVOLEFamily) (c : SenderPPRFCtx)
    (i : ℕ) : ProbComp WordSenderSlot :=
  let αi := c.alphas.getD i []; let ui := c.layer1.uBase.getD i []
  let vi := c.layer1.vBase.getD i []; let wi := c.layer1.wBase.getD i []
  if i < c.slot then wordSenderSimSlot F c.param c.layer1.delta αi ui vi
  else if i = c.slot then wordSenderPPRFChalSlot F c.param wi ui vi c.chal
  else wordSenderRealSlot F c.param wi αi ui vi

private noncomputable def wordRecvOTSlot (F : ExecSPVOLEFamily) (c : MultiTreeOTCtx)
    (i : ℕ) : ProbComp WordRecvSlot :=
  let αi := c.aux.alphas.getD i []; let ui := c.aux.layer1.uBase.getD i []
  let vi := c.aux.layer1.vBase.getD i []; let wi := c.aux.layer1.wBase.getD i []
  if i < c.aux.slot then wordRecvSimSlot F c.param c.aux.layer1.delta αi ui wi
  else if i = c.aux.slot then
    pure (wordRecvOTChalSlot F c.param wi αi vi c.aux.rootSeed c.tr c.chosen)
  else wordRecvRealSlot F c.param wi αi ui vi

private noncomputable def wordMultiTreeOTRed {Slot Out : Type} {F : ExecSPVOLEFamily}
    (C : RegularRingCode F.R) (n : ℕ) (auxBits tr : List Bool) (chosen : List (List Bool))
    (slotProg : MultiTreeOTCtx → ℕ → ProbComp Slot)
    (pack : ℕ → WordLayer1Out → List (List Bool) → List Slot → Out)
    (D : ℕ → Out → ProbComp Bool) : ProbComp Bool :=
  match (Decoder.option decMultiTreeOTAux).decode auxBits with
  | none => pure false
  | some aux =>
    if aux.slot < C.blocks n then do
      let slots ← (List.range (C.blocks n)).mapM (slotProg ⟨n, aux, tr, chosen⟩)
      D n (pack n aux.layer1 aux.alphas slots)
    else pure false

private noncomputable def wordMultiTreePPRFGuessRed (F : ExecSPVOLEFamily)
    (C : RegularRingCode F.R) (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool)
    (n : ℕ) (ch : GGM.PuncturedChallenge) : ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (C.blocks n) n
  match j? with
  | none => pure false
  | some j =>
    if j < C.blocks n then
      let l1 ← wordLayer1 n
      let αs0 ← (List.range (C.blocks n)).mapM fun _ => BitString.sampleList (F.d n)
      let αStarC := BitString.listRow (F.d n) 0 ch.key.puncturedPoint
      let αs := (List.range (C.blocks n)).map fun i => if i = j then αStarC else αs0.getD i []
      let slots ← (List.range (C.blocks n)).mapM (wordSenderPPRFSlot F ⟨n, j, l1, αs, ch⟩)
      D n (wordSenderPackCompress F C n l1 αs slots)
    else pure false

private def encSenderSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (p : SPVOLESenderView n (F.d n) (F.R.Carrier n) (List Bool) ×
      (BitString (F.d n) → F.R.Carrier n)) : WordSenderSlot :=
  ⟨F.toSPVOLEFamily.encodeSenderView n p.1, F.toSPVOLEFamily.encodeFieldVec n p.2⟩

private def encRecvSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (p : SPVOLEReceiverView n (F.R.Carrier n) (List Bool) ×
      (BitString (F.d n) → F.R.Carrier n)) : WordRecvSlot :=
  ⟨F.toSPVOLEFamily.encodeReceiverView n p.1, F.toSPVOLEFamily.encodeFieldVec n p.2⟩

private theorem eval_wordSenderSimSlot_eq (F : ExecSPVOLEFamily) (n : ℕ)
    (Δ α uBase vBase : List Bool) :
    ProbComp.eval (wordSenderSimSlot F n Δ α uBase vBase) =
      (ProbComp.eval (do
        let viewS ← spvoleSenderSim (F.toSPVOLEFamily.fixedGen n) (F.toSPVOLEFamily.leafEquiv n)
          (F.otFam.simOTR n) (BitString.ofList (F.d n) α)
          (F.R.decodeElem n uBase) (F.R.decodeElem n vBase)
        return (viewS, fun x => (if x = BitString.ofList (F.d n) α then F.R.decodeElem n uBase
          else 0) * F.R.decodeElem n Δ + viewS.v x))).map (encSenderSlot F n) := by
  simp only [wordSenderSimSlot, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [F.toSPVOLEFamily.eval_wordSimSPVOLESender_eq n, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun viewS => ?_)
  simpa only [Function.comp_def, PMF.pure_map, wordHonestShare, encSenderSlot,
    SPVOLEFamily.encodeSenderView, F.R.encodeElem_decodeElem_eq_listRow, BitString.listRow_zero,
    BitString.ofList_ofFn, BitString.ofList, ↓reduceIte] using
    congrArg (fun z => PMF.pure (WordSenderSlot.mk _ z)) (wordHonestShare_eq F.toSPVOLEFamily true
      n (F.R.decodeElem n Δ) (F.R.decodeElem n uBase) (BitString.ofList (F.d n) α) viewS.v)

private theorem eval_wordSenderRealSlot_eq (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α uBase vBase : List Bool) :
    ProbComp.eval (wordSenderRealSlot F n wBase α uBase vBase) =
      (ProbComp.eval (spvoleExec (F.toSPVOLEFamily.fixedGen n) (F.toSPVOLEFamily.leafEquiv n)
        (F.otFam.ot n) (F.R.decodeElem n wBase) (BitString.ofList (F.d n) α)
        (F.R.decodeElem n uBase) (F.R.decodeElem n vBase) >>= fun out =>
          pure (out.senderView, out.w))).map (encSenderSlot F n) := by
  simp only [wordSenderRealSlot, ProbComp.eval_bind, ProbComp.eval_pure, F.eval_wordSpvoleExec_eq n,
    PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.pure_map, encodeExecOut, encSenderSlot]

private theorem eval_wordRecvSimSlot_eq (F : ExecSPVOLEFamily) (n : ℕ)
    (Δ α uBase wBase : List Bool) :
    ProbComp.eval (wordRecvSimSlot F n Δ α uBase wBase) =
      (ProbComp.eval (spvoleReceiverSim (F.toSPVOLEFamily.fixedGen n) (F.otFam.simOTS n)
        (F.R.decodeElem n wBase) >>= fun viewR => pure (viewR, fun x =>
          F.toSPVOLEFamily.leafEquiv n (GGM.evalBits (F.toSPVOLEFamily.fixedGen n) viewR.rootSeed x)
            - (if x = BitString.ofList (F.d n) α then F.R.decodeElem n uBase else 0) *
              F.R.decodeElem n Δ))).map (encRecvSlot F n) := by
  simp only [wordRecvSimSlot, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [F.toSPVOLEFamily.eval_wordSimSPVOLEReceiver_eq n, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun viewR => ?_)
  simpa only [Function.comp_def, PMF.pure_map, encRecvSlot, SPVOLEFamily.encodeReceiverView,
    F.toSPVOLEFamily.wordTreeLeaves_eq n viewR.rootSeed, wordHonestShare,
    F.R.encodeElem_decodeElem_eq_listRow, BitString.listRow_zero, BitString.ofList_ofFn,
    Bool.false_eq_true, ↓reduceIte] using
    congrArg (fun z => PMF.pure (WordRecvSlot.mk _ z)) (wordHonestShare_eq F.toSPVOLEFamily false
      n (F.R.decodeElem n Δ) (F.R.decodeElem n uBase) (BitString.ofList (F.d n) α)
      (fun x => F.toSPVOLEFamily.leafEquiv n
        (GGM.evalBits (F.toSPVOLEFamily.fixedGen n) viewR.rootSeed x)))

private theorem eval_wordRecvRealSlot_eq (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α uBase vBase : List Bool) :
    ProbComp.eval (wordRecvRealSlot F n wBase α uBase vBase) =
      (ProbComp.eval (spvoleExec (F.toSPVOLEFamily.fixedGen n) (F.toSPVOLEFamily.leafEquiv n)
        (F.otFam.ot n) (F.R.decodeElem n wBase) (BitString.ofList (F.d n) α)
        (F.R.decodeElem n uBase) (F.R.decodeElem n vBase) >>= fun out =>
          pure (out.receiverView, out.v))).map (encRecvSlot F n) := by
  simp only [wordRecvRealSlot, ProbComp.eval_bind, ProbComp.eval_pure, F.eval_wordSpvoleExec_eq n,
    PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.pure_map, encodeExecOut, encRecvSlot]

private theorem wordSenderPackCompress_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (hdepth : ∀ n, C.blockDepth n = F.d n) (n : ℕ) (l1 : WordLayer1Out) (αs : List (List Bool))
    (xs : Fin (C.blocks n) → SPVOLESenderView n (F.d n) (F.R.Carrier n) (List Bool) ×
      (BitString (F.d n) → F.R.Carrier n)) :
    let p := svSenderCompress (C.parityCheckMatrixAt n (F.d n)) (F.R.decodeElem n l1.delta)
      (fun i => BitString.ofList (F.d n) (αs.getD i [])) (F.R.decodeVec n (C.blocks n) l1.uBase) xs
    wordSenderPackCompress F C n l1 αs (List.ofFn fun i => encSenderSlot F n (xs i)) =
      (l1.aux, F.R.encodeVOLECorr n p.1,
        List.ofFn fun i => F.toSPVOLEFamily.encodeSenderView n (p.2 i)) := by
  simp only [wordSenderPackCompress, svSenderCompress, BitRingFamily.encodeVOLECorr, encSenderSlot,
    SPVOLEFamily.encodeSenderView, SPVOLEFamily.encodeFieldVec, List.map_ofFn, Function.comp_def,
    C.syndrome_of_raw_eq n (F.d n) (hdepth n), ← F.R.encodeElem_decodeElem_eq_listRow]
  rw [C.mulVecBlocks_eq_mulVec_packBlocks_of_eq n (F.d n) (hdepth n) (fun i => (xs i).1.v),
    C.mulVecBlocks_eq_mulVec_packBlocks_of_eq n (F.d n) (hdepth n) (fun i => (xs i).2)]

private theorem wordRecvPackCompress_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (hdepth : ∀ n, C.blockDepth n = F.d n) (n : ℕ) (l1 : WordLayer1Out) (αs : List (List Bool))
    (xs : Fin (C.blocks n) →
      SPVOLEReceiverView n (F.R.Carrier n) (List Bool) × (BitString (F.d n) → F.R.Carrier n)) :
    let S := F.toSPVOLEFamily
    let p := svRecvCompress (S.fixedGen n) (S.leafEquiv n) (C.parityCheckMatrixAt n (F.d n))
      (F.R.decodeElem n l1.delta) (fun i => BitString.ofList (F.d n) (αs.getD i []))
      (F.R.decodeVec n (C.blocks n) l1.uBase) xs
    wordRecvPackCompress F C n l1 αs (List.ofFn fun i => encRecvSlot F n (xs i)) =
      (l1.aux, F.R.encodeVOLECorr n p.1,
        List.ofFn fun i => S.encodeReceiverView n (p.2 i)) := by
  simp only [wordRecvPackCompress, svRecvCompress, BitRingFamily.encodeVOLECorr, encRecvSlot,
    SPVOLEFamily.encodeReceiverView, SPVOLEFamily.encodeFieldVec, List.map_ofFn, Function.comp_def,
    C.syndrome_of_raw_eq n (F.d n) (hdepth n), ← F.R.encodeElem_decodeElem_eq_listRow,
    F.toSPVOLEFamily.wordTreeLeaves_eq n]
  rw [C.mulVecBlocks_eq_mulVec_packBlocks_of_eq n (F.d n) (hdepth n) (fun i => (xs i).2),
    C.mulVecBlocks_eq_mulVec_packBlocks_of_eq n (F.d n) (hdepth n)
      (fun i x => F.toSPVOLEFamily.leafEquiv n
        (GGM.evalBits (F.toSPVOLEFamily.fixedGen n) (xs i).1.rootSeed x))]

private theorem eval_multiTree_hybrid_mapM {Slot TSlot Out : Type} {d j : ℕ} (hj : j < d)
    (wSim wChal wReal : ℕ → ProbComp Slot) (tReal tSim : Fin d → ProbComp TSlot)
    (tChal : ProbComp TSlot) (enc : TSlot → Slot) (packW : List Slot → Out)
    (packT : (Fin d → TSlot) → Out) (D : Out → ProbComp Bool)
    (hSim : ∀ i : Fin d, i.val < j → ProbComp.eval (wSim i) = (ProbComp.eval (tSim i)).map enc)
    (hChal : ProbComp.eval (wChal j) = (ProbComp.eval tChal).map enc)
    (hReal : ∀ i : Fin d, j < i.val → ProbComp.eval (wReal i) = (ProbComp.eval (tReal i)).map enc)
    (hpack : ∀ xs : Fin d → TSlot, packW (List.ofFn fun i => enc (xs i)) = packT xs) :
    ProbComp.eval (((List.range d).mapM fun i => if i < j then wSim i else if i = j then wChal i
        else wReal i) >>= fun slots => D (packW slots)) =
      ProbComp.eval (tChal >>= Game.piSlotDistinguisher tReal tSim (fun xs => D (packT xs))
        ⟨j, hj⟩) := by
  rw [ProbComp.eval_bind, Game.eval_mapM_range_hybrid_eq_pi_update hj wSim wChal wReal tReal tSim
    tChal enc hSim hChal hReal, PMF.bind_map]
  simp_rw [Function.comp_def, hpack]
  rw [← ProbComp.eval_bind]
  exact (Game.eval_piSlotDistinguisher tReal tSim (fun xs => D (packT xs)) ⟨j, hj⟩ tChal).symm

private theorem eval_multiTree_sender_hybrid_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (hdepth : ∀ n, C.blockDepth n = F.d n)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool)
    (n j : ℕ) (hj : j < C.blocks n) (l1 : WordLayer1Out) (αs : List (List Bool))
    (wChal : ℕ → ProbComp WordSenderSlot) (tChal : ProbComp (SPVOLESenderView n (F.d n)
      (F.R.Carrier n) (List Bool) × (BitString (F.d n) → F.R.Carrier n)))
    (hChal : ProbComp.eval (wChal j) = (ProbComp.eval tChal).map (encSenderSlot F n)) :
    let S := F.toSPVOLEFamily; let uB := F.R.decodeVec n (C.blocks n) l1.uBase
    let vB := F.R.decodeVec n (C.blocks n) l1.vBase
    let α : Fin (C.blocks n) → BitString (F.d n) := fun i => BitString.ofList (F.d n) (αs.getD i [])
    ProbComp.eval (((List.range (C.blocks n)).mapM fun i =>
        if i < j then wordSenderSimSlot F n l1.delta (αs.getD i []) (l1.uBase.getD i [])
          (l1.vBase.getD i [])
        else if i = j then wChal i
        else wordSenderRealSlot F n (l1.wBase.getD i []) (αs.getD i []) (l1.uBase.getD i [])
          (l1.vBase.getD i [])) >>= fun slots => D n (wordSenderPackCompress F C n l1 αs slots)) =
      ProbComp.eval (tChal >>= Game.piSlotDistinguisher
        (svSenderTreeReal (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) α uB vB
          (F.R.decodeVec n (C.blocks n) l1.wBase))
        (svSenderTreeSim (S.fixedGen n) (S.leafEquiv n) (F.otFam.simOTR n)
          (F.R.decodeElem n l1.delta) α uB vB)
        (fun xs =>
          let p := svSenderCompress (C.parityCheckMatrixAt n (F.d n))
            (F.R.decodeElem n l1.delta) α uB xs
          D n (l1.aux, F.R.encodeVOLECorr n p.1,
            List.ofFn fun i => S.encodeSenderView n (p.2 i))) ⟨j, hj⟩) :=
  eval_multiTree_hybrid_mapM hj _ _ _ _ _ _ (encSenderSlot F n) _ _ (D n)
    (fun i _ => eval_wordSenderSimSlot_eq F n l1.delta (αs.getD i []) (l1.uBase.getD i [])
      (l1.vBase.getD i [])) hChal
    (fun i _ => eval_wordSenderRealSlot_eq F n (l1.wBase.getD i []) (αs.getD i [])
      (l1.uBase.getD i []) (l1.vBase.getD i []))
    (wordSenderPackCompress_eq F C hdepth n l1 αs)

private theorem eval_wordMultiTreeOTRecvRed_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (hdepth : ∀ n, C.blockDepth n = F.d n)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool)
    (n : ℕ) (chal : WordSampledOTRecvChal) :
    ProbComp.eval (wordMultiTreeOTRed C n chal.aux chal.trR chal.chosen (wordSenderOTSlot F)
        (wordSenderPackCompress F C) D) =
      ProbComp.eval (F.multiTreeWordToOTRecvDist C D n chal) := by
  unfold wordMultiTreeOTRed multiTreeWordToOTRecvDist wordSenderOTSlot
  cases (Decoder.option decMultiTreeOTAux).decode chal.aux with
  | none => rfl
  | some aux =>
    by_cases hj : aux.slot < C.blocks n
    · simp only [hj, ↓reduceIte, ↓reduceDIte, svToLayer2OTRecvDist, spvoleToOTRecvDist]
      simpa only [pure_bind] using eval_multiTree_sender_hybrid_eq F C hdepth D n aux.slot hj
        aux.layer1 aux.alphas _ (pure _) (by
          simp only [ProbComp.eval_pure, PMF.pure_map, wordSenderOTChalSlot, encSenderSlot,
            SPVOLEFamily.encodeSenderView, BitString.listRow_zero,
            ← F.R.encodeElem_decodeElem_eq_listRow, F.toSPVOLEFamily.wordTreeLeaves_eq n,
            F.toSPVOLEFamily.wordSum_encodeFieldVec n, F.R.wordSub_eq,
            F.otFam.toBaseOTFamily.wordCanonMsgs_eq, Equiv.refl_apply,
            F.toSPVOLEFamily.wordSenderOut_eq n, BitRingFamily.decodeVec])
    · simp [hj]

private theorem eval_wordSenderPPRFChalSlot_eq (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase uBase vBase : List Bool) (ch : GGM.PuncturedChallenge) :
    let S := F.toSPVOLEFamily
    let αStar := BitString.ofList (F.d n) ch.key.puncturedPoint
    ProbComp.eval (wordSenderPPRFChalSlot F n wBase uBase vBase ch) =
      (ProbComp.eval (do
        let sibSums := spvoleSibSumsOfCopath (S.fixedGen n) (S.decodePuncturedKey n ch.key)
        let trOT ← F.otFam.simOTR n (fun l => !(αStar l)) sibSums
        let vPunc := spvoleEvalPunc (S.fixedGen n) (S.leafEquiv n) (S.decodePuncturedKey n ch.key)
        let w := fun x => if x = αStar then S.leafEquiv n (BitString.ofList n ch.value) else vPunc x
        let msgSum := F.R.decodeElem n wBase -
          (S.leafEquiv n (BitString.ofList n ch.value) + ∑ y ∈ Finset.univ.erase αStar, vPunc y)
        let v := spvoleSenderOut (S.fixedGen n) (S.leafEquiv n) (F.R.decodeElem n vBase) αStar
          sibSums msgSum
        return (⟨αStar, F.R.decodeElem n uBase, F.R.decodeElem n vBase, sibSums, trOT, msgSum, v⟩,
          w))).map (encSenderSlot F n) := by
  have hpk : (⟨List.ofFn (BitString.ofList (F.d n) ch.key.puncturedPoint),
      F.otFam.toBaseOTFamily.wordCanonMsgs n ch.key.copath⟩ : GGM.PuncturedKeyWord) =
      .ofFinite (F.toSPVOLEFamily.decodePuncturedKey n ch.key) := by
    ext <;> simp [SPVOLEFamily.decodePuncturedKey, GGM.PuncturedKeyWord.ofFinite,
      F.otFam.toBaseOTFamily.wordCanonMsgs_eq]
  have hy := (BitString.listRow_zero n ch.value).trans
    (F.toSPVOLEFamily.encodeElem_leafEquiv n _).symm
  simp only [wordSenderPPRFChalSlot, ProbComp.eval_bind, ProbComp.eval_pure, hy,
    ← F.R.encodeElem_decodeElem_eq_listRow, BitString.listRow_zero, List.map_ofFn,
    Function.comp_def, hpk, F.toSPVOLEFamily.wordSibSumsOfCopath_eq n]
  rw [PMF.map_bind, show ProbComp.eval (F.otFam.wordSimOTR n _ _) =
      ProbComp.eval (F.otFam.simOTR n _ _) from by
    simpa only [Equiv.refl_apply] using F.otFam.eval_wordSimOTR_eq n _ _]
  refine congrArg (PMF.bind _) (funext fun trOT => ?_)
  simp only [PMF.pure_map, encSenderSlot, SPVOLEFamily.encodeSenderView,
    F.toSPVOLEFamily.wordSum_puncLeavesAt_zero n, F.R.wordSub_eq,
    F.toSPVOLEFamily.wordSenderOut_eq n, F.toSPVOLEFamily.wordPuncLeavesAt_eq n,
    show ∀ x y, F.R.wordAdd n (F.R.encodeElem n x) (F.R.encodeElem n y) =
      F.R.encodeElem n (x + y) from F.R.wordAdd_eq n]

private theorem eval_wordMultiTreePPRFGuessRed_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (hdepth : ∀ n, C.blockDepth n = F.d n) (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool)
    (n : ℕ) (ch : GGM.PuncturedChallenge) :
    ProbComp.eval (wordMultiTreePPRFGuessRed F C wordLayer1 D n ch) =
      ProbComp.eval ((F.multiTreeWordToPPRFAdv C wordLayer1 D n).guess () ch) := by
  simp only [wordMultiTreePPRFGuessRed, multiTreeWordToPPRFAdv, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun j? => ?_)
  rcases j? with _ | j
  · rfl
  · by_cases hj : j < C.blocks n
    · simp only [hj, ↓reduceIte, ↓reduceDIte, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun l1 => congrArg (PMF.bind _) (funext fun αs0 => ?_))
      let αs := (List.range (C.blocks n)).map fun i =>
        if i = j then BitString.listRow (F.d n) 0 ch.key.puncturedPoint else αs0.getD i []
      have hαeq : (fun i : Fin (C.blocks n) => BitString.ofList (F.d n) (αs.getD i [])) =
          Function.update (fun i : Fin (C.blocks n) => BitString.ofList (F.d n) (αs0.getD i []))
            ⟨j, hj⟩ (BitString.ofList (F.d n) ch.key.puncturedPoint) := funext fun i => by
        by_cases hij : i = ⟨j, hj⟩
        · subst hij; simp [αs, List.getD_eq_getElem?_getD, hj, BitString.listRow_zero]
        · simp [αs, hij, Fin.val_ne_of_ne hij, List.getD_eq_getElem?_getD, i.isLt]
      unfold wordSenderPPRFSlot
      rw [← ProbComp.eval_bind, eval_multiTree_sender_hybrid_eq F C hdepth D n j hj l1 αs
        (wChal := fun i => wordSenderPPRFChalSlot F n (l1.wBase.getD i []) (l1.uBase.getD i [])
          (l1.vBase.getD i []) ch)
        (hChal := eval_wordSenderPPRFChalSlot_eq F n _ _ _ ch)]
      simp only [hαeq, svToLayer2PPRFDist, spvoleToPPRFDist, pmf_norm, Function.update_self,
        BitRingFamily.decodeVec]
    · simp [hj]

private theorem eval_wordMultiTreeOTSenderRed_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (hdepth : ∀ n, C.blockDepth n = F.d n)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool)
    (n : ℕ) (chal : WordSampledOTSenderChal) :
    ProbComp.eval (wordMultiTreeOTRed C n chal.aux chal.trS chal.chosen (wordRecvOTSlot F)
        (wordRecvPackCompress F C) D) =
      ProbComp.eval (F.multiTreeWordToOTSenderDist C D n chal) := by
  unfold wordMultiTreeOTRed multiTreeWordToOTSenderDist wordRecvOTSlot
  cases (Decoder.option decMultiTreeOTAux).decode chal.aux with
  | none => rfl
  | some aux =>
    by_cases hj : aux.slot < C.blocks n
    · simp only [hj, ↓reduceIte, ↓reduceDIte, svToLayer2OTSenderDist, spvoleToOTSenderDist]
      simpa only [pure_bind] using eval_multiTree_hybrid_mapM hj _ _ _ _ _ (pure _)
        (encRecvSlot F n) _ _ (D n)
        (fun i _ => eval_wordRecvSimSlot_eq F n aux.layer1.delta (aux.alphas.getD i [])
          (aux.layer1.uBase.getD i []) (aux.layer1.wBase.getD i []))
        (by
          simp only [ProbComp.eval_pure, PMF.pure_map, wordRecvOTChalSlot, encRecvSlot,
            SPVOLEFamily.encodeReceiverView, BitString.listRow_zero,
            ← F.R.encodeElem_decodeElem_eq_listRow, F.toSPVOLEFamily.wordTreeLeaves_eq n,
            F.toSPVOLEFamily.wordSum_encodeFieldVec n, F.R.wordSub_eq,
            F.otFam.toBaseOTFamily.wordCanonMsgs_eq, Equiv.refl_apply,
            F.toSPVOLEFamily.wordSenderOut_eq n, BitRingFamily.decodeVec])
        (fun i _ => eval_wordRecvRealSlot_eq F n (aux.layer1.wBase.getD i [])
          (aux.alphas.getD i []) (aux.layer1.uBase.getD i []) (aux.layer1.vBase.getD i []))
        (wordRecvPackCompress_eq F C hdepth n aux.layer1 aux.alphas)
    · simp [hj]

private theorem isPPTOn_wordRecvSimSlot {F : ExecSPVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {Δ pt uB wB : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hΔ : ComputableInPolyTime Δ encIn encBits) (hpt : ComputableInPolyTime pt encIn encBits)
    (huB : ComputableInPolyTime uB encIn encBits) (hwB : ComputableInPolyTime wB encIn encBits) :
    IsPPTOn encIn encWordRecvSlot fun a =>
      wordRecvSimSlot F (param a) (Δ a) (pt a) (uB a) (wB a) := by
  let e1 := encProd encIn encWordSPVOLEReceiverView
  have hw := SPVOLEFamily.poly_wordTreeLeaves hF.toSPVOLE (encIn := e1) (hparam.comp (.fst _ _))
    (seed := fun p => p.2.rootSeed) (by polytime)
  have hv := poly_wordHonestShare hF.toSPVOLE false (encIn := e1) (hparam.comp (.fst _ _))
    (hΔ.comp (.fst _ _)) (hpt.comp (.fst _ _)) (huB.comp (.fst _ _)) hw
  exact ((SPVOLEFamily.isPPTOn_wordSimSPVOLEReceiver hF.toSPVOLE).preprocess
    (hparam.prod hwB)).map_pair (encWordRecvSlot_mk_polyTime (.snd _ _) hv)

private theorem poly_wordPackCompress {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hC : C.IsEfficient) {α View : Type} {encIn : α ↪ List Bool} {encView : View ↪ List Bool}
    {param : α → ℕ} {l1 : α → WordLayer1Out} {αs : α → List (List Bool)}
    {vBlks wBlks : α → List (List (List Bool))} {views : α → List View}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hl1 : ComputableInPolyTime l1 encIn encWordLayer1Out)
    (hαs : ComputableInPolyTime αs encIn (encList encBits))
    (hvBlks : ComputableInPolyTime vBlks encIn (encList (encList encBits)))
    (hwBlks : ComputableInPolyTime wBlks encIn (encList (encList encBits)))
    (hviews : ComputableInPolyTime views encIn (encList encView)) :
    ComputableInPolyTime (fun a => ((l1 a).aux, WordVOLECorr.mk (C.syndrome (param a) (αs a)
        (l1 a).uBase) (C.mulVecBlocks (param a) (vBlks a)) (BitString.listRow (F.R.bitLen
        (param a)) 0 (l1 a).delta) (C.mulVecBlocks (param a) (wBlks a)), views a))
      encIn (encProd encBits (encProd encWordVOLECorr (encList encView))) := by
  have _ := hC.ring.bitLen
  have hu := RegularRingCode.poly_syndrome hC hparam hαs
    (weights := fun a => (l1 a).uBase) (by polytime)
  have hΔ : ComputableInPolyTime (fun a => BitString.listRow (F.R.bitLen (param a)) 0 (l1 a).delta)
      encIn encBits := by polytime
  exact (by polytime : ComputableInPolyTime (fun a => (l1 a).aux) encIn encBits).prod
    ((encWordVOLECorr_mk_polyTime hu (RegularRingCode.poly_mulVecBlocks hC hparam hvBlks) hΔ
      (RegularRingCode.poly_mulVecBlocks hC hparam hwBlks)).prod hviews)

private theorem poly_wordSenderPackCompress {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hC : C.IsEfficient) {α : Type} {encIn : α ↪ List Bool} {param : α → ℕ}
    {l1 : α → WordLayer1Out} {αs : α → List (List Bool)} {slots : α → List WordSenderSlot}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hl1 : ComputableInPolyTime l1 encIn encWordLayer1Out)
    (hαs : ComputableInPolyTime αs encIn (encList encBits))
    (hsl : ComputableInPolyTime slots encIn (encList encWordSenderSlot)) :
    ComputableInPolyTime (fun a => wordSenderPackCompress F C (param a) (l1 a) (αs a) (slots a))
      encIn (encProd encBits (encProd encWordVOLECorr (encList encWordSPVOLESenderView))) := by
  unfold wordSenderPackCompress
  refine poly_wordPackCompress (F := F) hC hparam hl1 hαs ?_ ?_ ?_ <;> polytime

private theorem isPPTOn_wordSenderHybridSlot {F : ExecSPVOLEFamily} (hF : F.IsEfficient)
    {Ctx : Type} {encCtx : Ctx ↪ List Bool} {param slot : Ctx → ℕ} {l1 : Ctx → WordLayer1Out}
    {αs : Ctx → List (List Bool)} {chal : Ctx → ℕ → ProbComp WordSenderSlot}
    (hparam : ComputableInPolyTime param encCtx encUnary)
    (hslot : ComputableInPolyTime slot encCtx encUnary)
    (hl1 : ComputableInPolyTime l1 encCtx encWordLayer1Out)
    (hαs : ComputableInPolyTime αs encCtx (encList encBits))
    (hchal : IsPPTOn (encProd encCtx encUnary) encWordSenderSlot fun p => chal p.1 p.2) :
    IsPPTOn (encProd encCtx encUnary) encWordSenderSlot fun p =>
      let αi := (αs p.1).getD p.2 []; let ui := (l1 p.1).uBase.getD p.2 []
      let vi := (l1 p.1).vBase.getD p.2 []; let wi := (l1 p.1).wBase.getD p.2 []
      if p.2 < slot p.1 then wordSenderSimSlot F (param p.1) (l1 p.1).delta αi ui vi
      else if p.2 = slot p.1 then chal p.1 p.2
      else wordSenderRealSlot F (param p.1) wi αi ui vi := by
  let eL := encProd encCtx encUnary
  have hp : ComputableInPolyTime (fun p => param p.1) eL encUnary := by polytime
  have hΔ : ComputableInPolyTime (fun p => (l1 p.1).delta) eL encBits := by polytime
  have hα : ComputableInPolyTime (fun p => (αs p.1).getD p.2 []) eL encBits := by polytime
  have hu : ComputableInPolyTime (fun p => (l1 p.1).uBase.getD p.2 []) eL encBits := by polytime
  have hv : ComputableInPolyTime (fun p => (l1 p.1).vBase.getD p.2 []) eL encBits := by polytime
  have hw : ComputableInPolyTime (fun p => (l1 p.1).wBase.getD p.2 []) eL encBits := by polytime
  have hsim : IsPPTOn eL encWordSenderSlot fun p => wordSenderSimSlot F (param p.1) (l1 p.1).delta
      ((αs p.1).getD p.2 []) ((l1 p.1).uBase.getD p.2 []) ((l1 p.1).vBase.getD p.2 []) :=
    ((SPVOLEFamily.isPPTOn_wordSimSPVOLESender hF.toSPVOLE).preprocess
      (hp.prod (hα.prod (hu.prod hv)))).map_pair (encWordSenderSlot_mk_polyTime (.snd _ _)
        (poly_wordHonestShare hF.toSPVOLE true (encIn := encProd eL encWordSPVOLESenderView)
          (hp.comp (.fst _ _)) (hΔ.comp (.fst _ _)) (hα.comp (.fst _ _)) (hu.comp (.fst _ _))
          (vec := fun p => p.2.v) (by polytime)))
  have hreal : IsPPTOn eL encWordSenderSlot fun p => wordSenderRealSlot F (param p.1)
      ((l1 p.1).wBase.getD p.2 []) ((αs p.1).getD p.2 []) ((l1 p.1).uBase.getD p.2 [])
      ((l1 p.1).vBase.getD p.2 []) :=
    ((isPPTOn_wordSpvoleExec hF).preprocess (hp.prod (hw.prod (hα.prod (hu.prod hv))))).map_pair
      (by polytime : ComputableInPolyTime (fun q : (Ctx × ℕ) × WordSPVOLEExecOut =>
        WordSenderSlot.mk q.2.senderView q.2.w) (encProd eL encWordSPVOLEExecOut) encWordSenderSlot)
  realize_ppt

private theorem isPPTOn_multiTreeOTRed {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hC : C.IsEfficient) {Chal Slot Out : Type} {encChal : Chal ↪ List Bool}
    {encSlot : Slot ↪ List Bool} {encOut : Out ↪ List Bool} {getAux getTr : Chal → List Bool}
    {getChosen : Chal → List (List Bool)} {slotProg : MultiTreeOTCtx → ℕ → ProbComp Slot}
    {pack : ℕ → WordLayer1Out → List (List Bool) → List Slot → Out} {D : ℕ → Out → ProbComp Bool}
    (hAux : ComputableInPolyTime getAux encChal encBits)
    (hTr : ComputableInPolyTime getTr encChal encBits)
    (hCh : ComputableInPolyTime getChosen encChal (encList encBits))
    (hslot : IsPPTOn (encProd encMultiTreeOTCtx encUnary) encSlot fun p => slotProg p.1 p.2)
    (hpack : ComputableInPolyTime (fun p : MultiTreeOTCtx × List Slot =>
      pack p.1.param p.1.aux.layer1 p.1.aux.alphas p.2)
      (encProd encMultiTreeOTCtx (encList encSlot)) encOut)
    (hD : IsPPTOn (encProd encUnary encOut) encBool fun p => D p.1 p.2) :
    IsPPTOn (encProd encUnary encChal) encBool fun p =>
      wordMultiTreeOTRed C p.1 (getAux p.2) (getTr p.2) (getChosen p.2) slotProg pack D := by
  have _ := hC.blocks
  have _ := (Decoder.option decMultiTreeOTAux).computableInPolyTime
  have _ := ((hslot.mapMWith (list := fun c => List.range (C.blocks c.param))
      (by polytime)).bind_pair (hD.preprocess ((by polytime : ComputableInPolyTime
        (fun p : MultiTreeOTCtx × List Slot => p.1.param) _ encUnary).prod hpack))).preprocess
    (encMultiTreeOTCtx_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime) :
      ComputableInPolyTime (fun q : (ℕ × Chal) × MultiTreeOTAux =>
        MultiTreeOTCtx.mk q.1.1 q.2 (getTr q.1.2) (getChosen q.1.2))
      (encProd (encProd encUnary encChal) encMultiTreeOTAux) encMultiTreeOTCtx)
  realize_ppt [wordMultiTreeOTRed]

private theorem poly_ringListRow {F : ExecSPVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {p : α → ℕ} {w : α → List Bool}
    (hp : ComputableInPolyTime p encIn encUnary) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => BitString.listRow (F.R.bitLen (p a)) 0 (w a)) encIn encBits :=
  ComputableInPolyTime.bitsRowWithInput (hF.toSPVOLE.ring.bitLen.comp hp) (.const 0) hw

private theorem poly_otChalSlots {F : ExecSPVOLEFamily} (hF : F.IsEfficient) :
    let eL := encProd encMultiTreeOTCtx encUnary
    ComputableInPolyTime (fun p : MultiTreeOTCtx × ℕ =>
      wordSenderOTChalSlot F p.1.param (p.1.aux.layer1.wBase.getD p.2 [])
        (p.1.aux.alphas.getD p.2 []) (p.1.aux.layer1.uBase.getD p.2 [])
        (p.1.aux.layer1.vBase.getD p.2 []) p.1.aux.rootSeed p.1.chosen p.1.tr)
      eL encWordSenderSlot ∧
    ComputableInPolyTime (fun p : MultiTreeOTCtx × ℕ =>
      wordRecvOTChalSlot F p.1.param (p.1.aux.layer1.wBase.getD p.2 [])
        (p.1.aux.alphas.getD p.2 []) (p.1.aux.layer1.vBase.getD p.2 [])
        p.1.aux.rootSeed p.1.tr p.1.chosen) eL encWordRecvSlot := by
  have _ := hF.toSPVOLE.ot.d
  have _ := hF.toSPVOLE.ring.bitLen
  let eL := encProd encMultiTreeOTCtx encUnary
  have hp : ComputableInPolyTime (fun p => p.1.param) eL encUnary := by polytime
  have hsC : ComputableInPolyTime (fun p => BitString.listRow p.1.param 0 p.1.aux.rootSeed)
      eL encBits := by polytime
  have hw := SPVOLEFamily.poly_wordTreeLeaves hF.toSPVOLE hp hsC
  have hsum := BitRingFamily.poly_wordSum hF.toSPVOLE.ring hp hw
  have hwB := poly_ringListRow hF hp (w := fun p => p.1.aux.layer1.wBase.getD p.2 []) (by polytime)
  have hvB := poly_ringListRow hF hp (w := fun p => p.1.aux.layer1.vBase.getD p.2 []) (by polytime)
  have hα : ComputableInPolyTime (fun p =>
      BitString.listRow (F.d p.1.param) 0 (p.1.aux.alphas.getD p.2 [])) eL encBits := by polytime
  have hmsg := hF.toSPVOLE.ring.wordAdd.comp
    ((hp.prod hwB).prod (hF.toSPVOLE.ring.wordNeg.comp (hp.prod hsum)))
  have hch := BaseOTFamily.poly_wordCanonMsgs hF.toSPVOLE.ot hp
    (ws := fun p => p.1.chosen) (by polytime)
  have hv := SPVOLEFamily.poly_wordSenderOut hF.toSPVOLE hp hvB hα hch hmsg
  unfold wordSenderOTChalSlot wordRecvOTChalSlot
  refine ⟨encWordSenderSlot_mk_polyTime (encWordSPVOLESenderView_mk_polyTime hα ?_ hvB hch ?_
      hmsg hv) hw,
    encWordRecvSlot_mk_polyTime (encWordSPVOLEReceiverView_mk_polyTime hsC hwB ?_) hv⟩ <;> polytime

/-- Uniform strict-PPT certificate for `F.multiTreeWordToOTRecvDist`. -/
theorem isPPTOn_multiTreeWordToOTRecvDist {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient) (hdepth : ∀ n, C.blockDepth n = F.d n)
    {D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool}
    (hD : IsPPTOn encMultiTreeSenderInput encBool fun p => D p.1 p.2) :
    IsPPTOn encSampledOTRecvChalInput encBool fun p =>
      F.multiTreeWordToOTRecvDist C D p.1 p.2 := by
  refine IsPPTOn.congr ?_ (fun p => eval_wordMultiTreeOTRecvRed_eq F C hdepth D p.1 p.2)
  refine isPPTOn_multiTreeOTRed (F := F) (C := C) (encSlot := encWordSenderSlot) hC
    (by polytime) (by polytime) (by polytime) ?_
    (poly_wordSenderPackCompress hC (by polytime) (by polytime) (by polytime) (by polytime)) hD
  unfold wordSenderOTSlot
  refine isPPTOn_wordSenderHybridSlot hF (Ctx := MultiTreeOTCtx)
    (param := fun c => c.param) (slot := fun c => c.aux.slot) (l1 := fun c => c.aux.layer1)
    (αs := fun c => c.aux.alphas)
    (chal := fun c i => pure (wordSenderOTChalSlot F c.param (c.aux.layer1.wBase.getD i [])
      (c.aux.alphas.getD i []) (c.aux.layer1.uBase.getD i []) (c.aux.layer1.vBase.getD i [])
      c.aux.rootSeed c.chosen c.tr))
    ?_ ?_ ?_ ?_ (poly_otChalSlots hF).1.isPPTOn <;> polytime

private theorem isPPTOn_wordSenderPPRFChalSlot {F : ExecSPVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn (encProd encSenderPPRFCtx encUnary) encWordSenderSlot fun p =>
      wordSenderPPRFChalSlot F p.1.param (p.1.layer1.wBase.getD p.2 [])
        (p.1.layer1.uBase.getD p.2 []) (p.1.layer1.vBase.getD p.2 []) p.1.chal := by
  have _ := hF.toSPVOLE.ot.d
  let eL := encProd encSenderPPRFCtx encUnary
  have hp : ComputableInPolyTime (fun p => p.1.param) eL encUnary := by polytime
  have hchal : ComputableInPolyTime (fun p => p.1.chal) eL GGM.encPuncturedChallenge := by polytime
  have hkey := GGM.encPuncturedChallenge_key_polyTime hchal
  have hαC := ComputableInPolyTime.bitsRowWithInput (hF.toSPVOLE.ot.d.comp hp) (.const 0)
    (GGM.encPuncturedKeyWord_puncturedPoint_polyTime hkey)
  have hnot : ComputableInPolyTime (fun p =>
      (BitString.listRow (F.d p.1.param) 0 p.1.chal.key.puncturedPoint).map Bool.not) eL encBits :=
    by polytime
  have hpkC := GGM.encPuncturedKeyWord_mk_polyTime hαC (BaseOTFamily.poly_wordCanonMsgs
    hF.toSPVOLE.ot hp (GGM.encPuncturedKeyWord_copath_polyTime hkey))
  have hsib := SPVOLEFamily.poly_wordSibSumsOfCopath hF.toSPVOLE hp hpkC
  let p1 := ComputableInPolyTime.fst eL encBits
  have hp1 := hp.comp p1
  have hy1 := ComputableInPolyTime.bitsRowWithInput hp1 (.const 0)
    ((GGM.encPuncturedChallenge_value_polyTime hchal).comp p1)
  have hvB1 := poly_ringListRow hF hp1 (w := fun q => q.1.1.layer1.vBase.getD q.1.2 [])
    (by polytime)
  let s := hF.toSPVOLE
  have hmsg1 := s.ring.wordAdd.comp ((hp1.prod (poly_ringListRow hF hp1 (w := fun q =>
    q.1.1.layer1.wBase.getD q.1.2 []) (by polytime))).prod (s.ring.wordNeg.comp (hp1.prod
      (s.ring.wordAdd.comp ((hp1.prod hy1).prod (BitRingFamily.poly_wordSum s.ring hp1
        (SPVOLEFamily.poly_wordPuncLeavesAt s hp1 (hpkC.comp p1) (hαC.comp p1)
          (s.ring.wordZero.comp hp1))))))))
  exact (s.ot.wordSimOTR.preprocess (hp.prod (hnot.prod hsib))).map_pair
    (encWordSenderSlot_mk_polyTime (encWordSPVOLESenderView_mk_polyTime (hαC.comp p1)
      (poly_ringListRow hF hp1 (w := fun q => q.1.1.layer1.uBase.getD q.1.2 []) (by polytime))
      hvB1 (hsib.comp p1) (.snd _ _) hmsg1 (SPVOLEFamily.poly_wordSenderOut s hp1 hvB1
        (hαC.comp p1) (hsib.comp p1) hmsg1))
      (SPVOLEFamily.poly_wordPuncLeavesAt s hp1 (hpkC.comp p1) (hαC.comp p1) hy1))

private theorem poly_senderPPRFCtx {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient) :
    let eIn := encProd encUnary (encProd encUnit GGM.encPuncturedChallenge)
    let eA := encProd (encProd (encProd eIn encUnary) encWordLayer1Out) (encList encBits)
    ComputableInPolyTime
      (fun q : (((ℕ × Unit × GGM.PuncturedChallenge) × ℕ) × WordLayer1Out) × List (List Bool) =>
        SenderPPRFCtx.mk q.1.1.1.1 q.1.1.2 q.1.2 ((List.range (C.blocks q.1.1.1.1)).map fun i =>
          if i = q.1.1.2 then BitString.listRow (F.d q.1.1.1.1) 0 q.1.1.1.2.2.key.puncturedPoint
          else q.2.getD i []) q.1.1.1.2.2) eA encSenderPPRFCtx := by
  have _ := hC.blocks
  have _ := hF.toSPVOLE.ot.d
  let eA := encProd (encProd (encProd (encProd encUnary (encProd encUnit GGM.encPuncturedChallenge))
    encUnary) encWordLayer1Out) (encList encBits)
  have _ := GGM.encPuncturedKeyWord_puncturedPoint_polyTime
    (GGM.encPuncturedChallenge_key_polyTime (by realize_ppt : ComputableInPolyTime
      (fun p => p.1.1.1.1.2.2) (encProd eA encUnary) GGM.encPuncturedChallenge))
  have hupd := ComputableInPolyTime.mapWithInput (encIn := eA)
    (list := fun q => List.range (C.blocks q.1.1.1.1))
    (f := fun q i => if i = q.1.1.2 then
      BitString.listRow (F.d q.1.1.1.1) 0 q.1.1.1.2.2.key.puncturedPoint else q.2.getD i [])
    (by realize_ppt) (by polytime)
  refine encSenderPPRFCtx_mk_polyTime ?_ ?_ ?_ hupd ?_ <;> realize_ppt

private theorem isPPTOn_sampleAlphas {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient) {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary) :
    IsPPTOn encIn (encList encBits) fun a =>
      (List.range (C.blocks (p a))).mapM fun _ => BitString.sampleList (F.d (p a)) := by
  have _ := hC.blocks
  have _ := hF.toSPVOLE.ot.d
  exact (by realize_ppt : IsPPTOn (encProd encIn encUnary) encBits fun q =>
    BitString.sampleList (F.d (p q.1))).mapMWith (by realize_ppt)

/-- Uniform strict-PPT two-stage certificate for `F.multiTreeWordToPPRFAdv`. -/
theorem isPPT_multiTreeWordToPPRFAdv {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient) (hdepth : ∀ n, C.blockDepth n = F.d n)
    {wordLayer1 : ℕ → ProbComp WordLayer1Out}
    (hL1 : IsPPTOn encUnary encWordLayer1Out wordLayer1)
    {D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool}
    (hD : IsPPTOn encMultiTreeSenderInput encBool fun p => D p.1 p.2) :
    TwoStage.IsPPT encUnit encBits GGM.encPuncturedChallenge encBool encUnit
      (F.multiTreeWordToPPRFAdv C wordLayer1 D) where
  choose := by have _ := hF.toSPVOLE.ot.d; realize_ppt [multiTreeWordToPPRFAdv]
  guess := by
    refine IsPPTOn.congr
      (?_ : IsPPTOn (encProd encUnary (encProd encUnit GGM.encPuncturedChallenge))
        encBool fun p => wordMultiTreePPRFGuessRed F C wordLayer1 D p.1 p.2.2)
      (fun ⟨n, _, ch⟩ => eval_wordMultiTreePPRFGuessRed_eq F C hdepth wordLayer1 D n ch)
    have _ := hC.blocks
    have _ := hF.toSPVOLE.ot.d
    have hslot : IsPPTOn (encProd encSenderPPRFCtx encUnary) encWordSenderSlot
        (fun p => wordSenderPPRFSlot F p.1 p.2) := by
      unfold wordSenderPPRFSlot
      refine isPPTOn_wordSenderHybridSlot hF (Ctx := SenderPPRFCtx)
        (chal := fun c i => wordSenderPPRFChalSlot F c.param (c.layer1.wBase.getD i [])
          (c.layer1.uBase.getD i []) (c.layer1.vBase.getD i []) c.chal)
        ?_ ?_ ?_ ?_ (isPPTOn_wordSenderPPRFChalSlot hF) <;> polytime
    have hrun := (hslot.mapMWith (list := fun c => List.range (C.blocks c.param))
        (by polytime)).bind_pair (hD.preprocess ((by polytime : ComputableInPolyTime
          (fun p : SenderPPRFCtx × List WordSenderSlot => p.1.param) _ encUnary).prod
        (poly_wordSenderPackCompress hC (param := fun p => p.1.param) (l1 := fun p => p.1.layer1)
          (αs := fun p => p.1.alphas) (slots := fun p => p.2) (by polytime) (by polytime)
          (by polytime) (by polytime))))
    let eJ := encProd (encProd encUnary (encProd encUnit GGM.encPuncturedChallenge)) encUnary
    have _ := (hL1.preprocess (by realize_ppt : ComputableInPolyTime (fun p => p.1.1) eJ
        encUnary)).bind_pair ((isPPTOn_sampleAlphas hF hC (encIn := encProd eJ encWordLayer1Out)
      (p := fun p => p.1.1.1) (by realize_ppt)).bind_pair (hrun.preprocess
        (poly_senderPPRFCtx hF hC)))
    realize_ppt [wordMultiTreePPRFGuessRed]

/-- Uniform strict-PPT certificate for `F.multiTreeWordToOTSenderDist`. -/
theorem isPPTOn_multiTreeWordToOTSenderDist {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient) (hdepth : ∀ n, C.blockDepth n = F.d n)
    {D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool}
    (hD : IsPPTOn encMultiTreeRecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encSampledOTSenderChalInput encBool fun p =>
      F.multiTreeWordToOTSenderDist C D p.1 p.2 := by
  refine IsPPTOn.congr ?_ (fun p => eval_wordMultiTreeOTSenderRed_eq F C hdepth D p.1 p.2)
  let eL := encProd encMultiTreeOTCtx encUnary
  have hp : ComputableInPolyTime (fun p => p.1.param) eL encUnary := by polytime
  have hα : ComputableInPolyTime (fun p => p.1.aux.alphas.getD p.2 []) eL encBits := by polytime
  have hu : ComputableInPolyTime (fun p => p.1.aux.layer1.uBase.getD p.2 []) eL encBits := by
    polytime
  have hv : ComputableInPolyTime (fun p => p.1.aux.layer1.vBase.getD p.2 []) eL encBits := by
    polytime
  have hw : ComputableInPolyTime (fun p => p.1.aux.layer1.wBase.getD p.2 []) eL encBits := by
    polytime
  have _ := isPPTOn_wordRecvSimSlot hF hp (Δ := fun p => p.1.aux.layer1.delta) (by polytime)
    hα hu hw
  have _ : IsPPTOn eL encWordRecvSlot fun p => wordRecvRealSlot F p.1.param
      (p.1.aux.layer1.wBase.getD p.2 []) (p.1.aux.alphas.getD p.2 [])
      (p.1.aux.layer1.uBase.getD p.2 []) (p.1.aux.layer1.vBase.getD p.2 []) :=
    ((isPPTOn_wordSpvoleExec hF).preprocess (hp.prod (hw.prod (hα.prod (hu.prod hv))))).map_pair
      (by polytime : ComputableInPolyTime (fun q : (MultiTreeOTCtx × ℕ) × WordSPVOLEExecOut =>
        WordRecvSlot.mk q.2.receiverView q.2.v) (encProd eL encWordSPVOLEExecOut) encWordRecvSlot)
  have _ := (poly_otChalSlots hF).2
  let eP := encProd encMultiTreeOTCtx (encList encWordRecvSlot)
  have hmapTree := ComputableInPolyTime.mapWithInput (encIn := eP)
    (list := fun p : MultiTreeOTCtx × List WordRecvSlot => p.2)
    (f := fun p sl => F.toSPVOLEFamily.wordTreeLeaves p.1.param sl.view.rootSeed) (by polytime)
    (SPVOLEFamily.poly_wordTreeLeaves hF.toSPVOLE (encIn := encProd eP encWordRecvSlot)
      (param := fun q => q.1.1.param) (seed := fun q => q.2.view.rootSeed)
      (by polytime) (by polytime))
  refine isPPTOn_multiTreeOTRed (F := F) (C := C) (encSlot := encWordRecvSlot) hC
    (by polytime) (by polytime) (by polytime) (by realize_ppt [wordRecvOTSlot]) ?_ hD
  unfold wordRecvPackCompress
  refine poly_wordPackCompress (F := F) hC ?_ ?_ ?_ ?_ hmapTree ?_ <;> polytime

/-! ## 3. Shared Multi-Tree Layer-2 Hybrid Discharge Theorems -/

section Discharge

variable (F : ExecSPVOLEFamily) (C : RegularRingCode F.R) {Aux : ℕ → Type}
  (encAux : ∀ n, Aux n → List Bool)
  (layer1 : ∀ n, ProbComp (Layer1Out (F.R.Carrier n) (Aux n) (C.blocks n)))

private noncomputable def senderHybGame
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n k : ℕ) :
    Game :=
  let S := F.toSPVOLEFamily
  (ProbComp.eval (layer1 n)).bind fun l1 =>
    (PMF.uniformOfFintype (Fin (C.blocks n) → BitString (F.d n))).bind fun α =>
      ProbComp.eval (OracleComp.pi (Game.hybridFamily
        (svSenderTreeReal (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) α l1.uBase l1.vBase
          l1.wBase)
        (svSenderTreeSim (S.fixedGen n) (S.leafEquiv n) (F.otFam.simOTR n) l1.delta α l1.uBase
          l1.vBase) k) >>= fun xs =>
        let p := svSenderCompress (C.parityCheckMatrixAt n (F.d n)) l1.delta α l1.uBase xs
        D n (encAux n l1.aux, F.R.encodeVOLECorr n p.1,
          List.ofFn fun i => S.encodeSenderView n (p.2 i)))

private noncomputable def senderOTDist
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n : ℕ)
    (j : Fin (C.blocks n)) (l1W : WordLayer1Out) (α : Fin (C.blocks n) → BitString (F.d n))
    (s : BitString n) (p : (Fin (F.d n) → BitString n) × List Bool) : ProbComp Bool :=
  let S := F.toSPVOLEFamily
  svToLayer2OTRecvDist (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) (F.otFam.simOTR n)
    (C.parityCheckMatrixAt n (F.d n)) (F.R.decodeElem n l1W.delta) α
    (F.R.decodeVec n (C.blocks n) l1W.uBase) (F.R.decodeVec n (C.blocks n) l1W.vBase)
    (F.R.decodeVec n (C.blocks n) l1W.wBase) (fun q => D n (l1W.aux, F.R.encodeVOLECorr n q.1,
      List.ofFn fun i => S.encodeSenderView n (q.2 i))) j s p

private noncomputable def senderPPRFK
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n : ℕ)
    (j : Fin (C.blocks n)) (l1W : WordLayer1Out) (α : Fin (C.blocks n) → BitString (F.d n))
    (r : PuncturedKey n (F.d n) × BitString n) : Game :=
  let S := F.toSPVOLEFamily
  ProbComp.eval (svToLayer2PPRFDist (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n)
    (F.otFam.simOTR n) (C.parityCheckMatrixAt n (F.d n)) (F.R.decodeElem n l1W.delta) α
    (F.R.decodeVec n (C.blocks n) l1W.uBase) (F.R.decodeVec n (C.blocks n) l1W.vBase)
    (F.R.decodeVec n (C.blocks n) l1W.wBase) (fun p => D n (l1W.aux, F.R.encodeVOLECorr n p.1,
      List.ofFn fun i => S.encodeSenderView n (p.2 i))) j r)

private noncomputable def senderMidGame
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n j : ℕ) :
    Game :=
  (ProbComp.eval (layer1 n)).bind fun l1 =>
    (PMF.uniformOfFintype (Fin (C.blocks n) → BitString (F.d n))).bind fun α =>
      if hj : j < C.blocks n then
        (pprfRealDist (F.toSPVOLEFamily.fixedGen n) (α ⟨j, hj⟩)).bind fun r =>
          senderPPRFK F C D n ⟨j, hj⟩ (encodeLayer1Out F.R n (encAux n) l1) α r
      else PMF.pure false

private theorem eval_multiTreeOT_game_eq {Out : Type} (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (hL1_eq : ∀ n, ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n))) (n : ℕ)
    (otRun : (Fin (F.d n) → Bool → BitString n) → (Fin (F.d n) → Bool) → ProbComp Out)
    (wordDist : (j : Fin (C.blocks n)) → WordLayer1Out → (Fin (C.blocks n) → BitString (F.d n)) →
      BitString n → (Fin (F.d n) → Bool → BitString n) → (Fin (F.d n) → Bool) → Out → ProbComp Bool)
    (body : ℕ → Layer1Out (F.R.Carrier n) (Aux n) (C.blocks n) →
      (Fin (C.blocks n) → BitString (F.d n)) → Game)
    (hstep : ∀ (j : ℕ) (hj : j < C.blocks n) (l1 : Layer1Out (F.R.Carrier n) (Aux n) (C.blocks n)),
      l1 ∈ (ProbComp.eval (layer1 n)).support → ∀ (α : Fin (C.blocks n) → BitString (F.d n)),
        ((PMF.uniformOfFintype (BitString n)).bind fun s =>
          let m := spvoleLevelSums (F.toSPVOLEFamily.fixedGen n) (F.d n) s
          let γ := fun l => !(α ⟨j, hj⟩ l)
          ProbComp.eval (otRun m γ >>=
            wordDist ⟨j, hj⟩ (encodeLayer1Out F.R n (encAux n) l1) α s m γ)) = body j l1 α) :
    (ProbComp.eval do
        let inp ← F.multiTreeOTSample C wordLayer1 n
        let m := F.otFam.toBaseOTFamily.decodePairs n inp.m
        let γ := BitString.ofList (F.d n) inp.choices
        let o ← otRun m γ
        match (Decoder.option decMultiTreeOTAux).decode inp.aux with
        | none => pure false
        | some aux => (if hj : aux.slot < C.blocks n then
            wordDist ⟨aux.slot, hj⟩ aux.layer1 (fun i => BitString.ofList (F.d n)
              (aux.alphas.getD i.val [])) (BitString.ofList n aux.rootSeed) m γ o
          else pure false)) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => (ProbComp.eval (layer1 n)).bind fun l1 =>
          (PMF.uniformOfFintype (Fin (C.blocks n) → BitString (F.d n))).bind fun α =>
            body j l1 α := by
  have hdec0 := (Decoder.option decMultiTreeOTAux).decode_enc none
  rw [ProbComp.eval_bind, eval_multiTreeOTSample_bind F C encAux layer1 wordLayer1 hL1_eq n _
    (by simp only [hdec0, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const])]
  refine PMF.bind_congr_on_support _ _ _ fun j? hj? => ?_
  cases j? with
  | none => rfl
  | some j =>
    have hj := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
    simp only [hj, ↓reduceIte, Option.elim_some]
    refine PMF.bind_congr_on_support _ _ _ fun l1 hl1 => congrArg (PMF.bind _) (funext fun α =>
      (hstep j hj l1 hl1 α) ▸ congrArg (PMF.bind _) (funext fun s => ?_))
    obtain ⟨hα, hch, hls⟩ := eval_multiTreeOTSample_decode F C n j hj α s
    simp only [(Decoder.option decMultiTreeOTAux).decode_enc, hj, ↓reduceDIte, hα, hch, hls,
      BitString.ofList_ofFn, ProbComp.eval_bind]

private theorem negligible_hybrid_endpoints {hyb : ℕ → ℕ → Game} {f : ℕ → ℝ≥0}
    (hC : PolynomiallyBounded C.blocks) (hf : Negligible f)
    (hstep : ∀ n, Game.advantage (hyb n 0) (hyb n (C.blocks n)) ≤
      (C.blocks n : ℝ≥0) * f n + ((2 : ℝ≥0) ^ n)⁻¹) :
    Negligible fun n => Game.advantage (hyb n 0) (hyb n (C.blocks n)) := by
  have _ : Negligible fun n => ((2 : ℝ≥0) ^ n)⁻¹ := negligible_inv_two_pow
  negligible using hstep

private theorem sender_otRecvReal_eq (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (hL1_eq : ∀ n, ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n : ℕ) :
    F.otFam.toBaseOTFamily.sampledOTRecvRealGame (F.multiTreeOTSample C wordLayer1)
        (F.multiTreeWordToOTRecvDist C D) n =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) (senderHybGame F C encAux layer1 D n) := by
  simp only [BaseOTFamily.sampledOTRecvRealGame, multiTreeWordToOTRecvDist,
    F.otFam.toBaseOTFamily.decodeMsgs_ofFn]
  refine eval_multiTreeOT_game_eq F C encAux layer1 wordLayer1 hL1_eq n (F.otFam.ot n).exec
    (fun j l1W α s _ _ r => senderOTDist F C D n j l1W α s (r.chosen, r.receiverTranscript)) _
    fun j hj l1 _ α => ?_
  rw [← Game.eval_piSlotDistinguisher_real (j := ⟨j, hj⟩)]
  simp only [senderOTDist, svSenderTreeReal, svToLayer2OTRecvDist, encodeLayer1Out,
    F.R.decodeElem_encodeElem, F.R.decodeVec_encodeVec, bind_assoc, pure_bind]
  exact (spvoleExec_eval_sender_real_eq ..).symm

private theorem sender_otRecvIdeal_eq (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (hL1_eq : ∀ n, ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n : ℕ) :
    F.otFam.toBaseOTFamily.sampledOTRecvIdealGame (F.multiTreeOTSample C wordLayer1)
        (F.multiTreeWordToOTRecvDist C D) n =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) (senderMidGame F C encAux layer1 D n) := by
  simp only [BaseOTFamily.sampledOTRecvIdealGame, multiTreeWordToOTRecvDist,
    F.otFam.toBaseOTFamily.decodeMsgs_ofFn]
  refine eval_multiTreeOT_game_eq F C encAux layer1 wordLayer1 hL1_eq n
    (fun m γ => F.otFam.simOTR n γ (fun i => m i (γ i)))
    (fun j l1W α s m γ trR => senderOTDist F C D n j l1W α s (fun i => m i (γ i), trR)) _
    fun j hj l1 _ α => ?_
  simp only [hj, ↓reduceDIte, senderOTDist, senderPPRFK, svToLayer2OTRecvDist, svToLayer2PPRFDist,
    encodeLayer1Out, F.R.decodeElem_encodeElem, F.R.decodeVec_encodeVec]
  exact spvoleExec_eval_sender_otSim_eq (F.toSPVOLEFamily.fixedGen n)
    (F.toSPVOLEFamily.leafEquiv n) (F.otFam.simOTR n) (l1.wBase ⟨j, hj⟩) (α ⟨j, hj⟩)
    (l1.uBase ⟨j, hj⟩) (l1.vBase ⟨j, hj⟩) _

private theorem eval_multiTreeWordToPPRFAdv_guess_eq (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n : ℕ)
    (pk : PuncturedKey n (F.d n)) (y : BitString n) :
    ProbComp.eval ((F.multiTreeWordToPPRFAdv C wordLayer1 D n).guess ()
        ⟨.ofFinite pk, List.ofFn y⟩) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => if hj : j < C.blocks n then
          (ProbComp.eval (wordLayer1 n)).bind fun l1W =>
            (ProbComp.eval ((List.range (C.blocks n)).mapM fun _ =>
              BitString.sampleList (F.d n))).bind fun αs => senderPPRFK F C D n ⟨j, hj⟩ l1W
                (Function.update (fun i : Fin (C.blocks n) =>
                  BitString.ofList (F.d n) (αs.getD i [])) ⟨j, hj⟩ pk.puncturedPoint) (pk, y)
        else PMF.pure false := by
  simp only [multiTreeWordToPPRFAdv, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun j? => ?_)
  cases j? with
  | none => rfl
  | some j =>
    by_cases hj : j < C.blocks n
    · simp only [hj, ↓reduceDIte, Option.elim_some, ProbComp.eval_bind, senderPPRFK,
        F.toSPVOLEFamily.decodePuncturedKey_ofFinite]
      simp only [GGM.PuncturedKeyWord.ofFinite, BitString.ofList_ofFn]
    · simp [hj]

private theorem sender_pprfReal_eq (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (hL1_eq : ∀ n, ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n : ℕ) :
    ProbComp.eval (GGM.pprfSelectiveRealGame F.generator F.d
        (F.multiTreeWordToPPRFAdv C wordLayer1 D) n) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) (senderMidGame F C encAux layer1 D n) := by
  refine Eq.trans ?_ ((eval_multiTreePPRF_bind F C encAux layer1 wordLayer1 hL1_eq n
    (pprfRealDist (F.toSPVOLEFamily.fixedGen n)) (senderPPRFK F C D n)).trans ?_)
  · have hch : (F.multiTreeWordToPPRFAdv C wordLayer1 D n).choose () =
        (BitString.sampleList (F.d n) >>= fun αStar => pure (αStar, ())) := rfl
    simp only [GGM.pprfSelectiveRealGame, hch, pprfRealDist, pmf_norm, BitString.eval_sampleList,
      BitString.uniformList, List.length_ofFn, ↓reduceIte,
      F.toSPVOLEFamily.ggmPunctureWord_ofFn_fixedGen, ← F.toSPVOLEFamily.ofFn_evalBits_fixedGen]
    simp_rw [eval_multiTreeWordToPPRFAdv_guess_eq, puncturedPoint_ggmPuncture]
  · refine PMF.bind_congr_on_support _ _ _ fun j? hj? => ?_
    cases j? with
    | none => rfl
    | some j => simp only [ProbComp.lt_of_mem_support_sampleUniformInterval hj?, ↓reduceDIte,
        Option.elim_some, senderMidGame]

private theorem sender_pprfIdeal_eq (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (hL1_eq : ∀ n, ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (hL1_valid : ∀ n l1, l1 ∈ (ProbComp.eval (layer1 n)).support →
      ∀ i, l1.wBase i = l1.uBase i * l1.delta + l1.vBase i)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n : ℕ) :
    ProbComp.eval (GGM.pprfSelectiveIdealGame F.generator F.d
        (F.multiTreeWordToPPRFAdv C wordLayer1 D) n) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => senderHybGame F C encAux layer1 D n (j + 1) := by
  refine Eq.trans ?_ ((eval_multiTreePPRF_bind F C encAux layer1 wordLayer1 hL1_eq n
    (pprfIdealDist (F.toSPVOLEFamily.fixedGen n)) (senderPPRFK F C D n)).trans ?_)
  · have hch : (F.multiTreeWordToPPRFAdv C wordLayer1 D n).choose () =
        (BitString.sampleList (F.d n) >>= fun αStar => pure (αStar, ())) := rfl
    simp only [GGM.pprfSelectiveIdealGame, hch, pprfIdealDist, pmf_norm,
      BitString.eval_sampleList, BitString.uniformList, List.length_ofFn, ↓reduceIte,
      F.toSPVOLEFamily.ggmPunctureWord_ofFn_fixedGen]
    simp_rw [eval_multiTreeWordToPPRFAdv_guess_eq, puncturedPoint_ggmPuncture]
  · refine PMF.bind_congr_on_support _ _ _ fun j? hj? => ?_
    cases j? with
    | none => rfl
    | some j =>
      have hj := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
      simp only [hj, ↓reduceDIte, Option.elim_some, senderHybGame, senderPPRFK, encodeLayer1Out,
        F.R.decodeElem_encodeElem, F.R.decodeVec_encodeVec]
      refine PMF.bind_congr_on_support _ _ _ fun l1 hl1 =>
        congrArg (PMF.bind _) (funext fun α => ?_)
      rw [← Game.eval_piSlotDistinguisher_ideal (j := ⟨j, hj⟩)]
      simp only [svSenderTreeSim, svToLayer2PPRFDist, bind_assoc, pure_bind]
      exact spvoleToPPRFDist_ideal_eq_sim (F.toSPVOLEFamily.fixedGen n)
        (F.toSPVOLEFamily.leafEquiv n) (F.otFam.simOTR n) (hL1_valid n l1 hl1 ⟨j, hj⟩)
        (α ⟨j, hj⟩) _

/-- Shared Layer-2 corrupted-sender hybrid step: given `F.otFam.toBaseOTFamily.SampledOTRecvInd`
and `PseudorandomGenerator F.generator F.genLen`, replacing `C.blocks n` real interactive SPVOLE
trees by `spvoleSenderSim` trees after any valid strict-PPT Layer-1 sampler yields negligible
distinguishing advantage. -/
theorem multiTree_spvole_corruptSender_negligible_of_sampledOTRecvInd_prg
    {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient) (hdepth : ∀ n, C.blockDepth n = F.d n)
    (L1 : MultiTreeLayer1 F C) (hL1 : L1.IsEfficient)
    (hOT : F.otFam.toBaseOTFamily.SampledOTRecvInd)
    (hPRG : PseudorandomGenerator F.generator F.genLen)
    {D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool}
    (hD : IsPPTOn encMultiTreeSenderInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      let S := F.toSPVOLEFamily
      Game.advantage
        (ProbComp.eval do
          let l1 ← L1.sample n
          let α ← ProbComp.uniform (Fin (C.blocks n) → BitString (F.d n))
          let xs ← OracleComp.pi (svSenderTreeReal (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n)
            α l1.uBase l1.vBase l1.wBase)
          let p := svSenderCompress (C.parityCheckMatrixAt n (F.d n)) l1.delta α l1.uBase xs
          D n (L1.encAux n l1.aux, F.R.encodeVOLECorr n p.1,
            List.ofFn fun i => S.encodeSenderView n (p.2 i)))
        (ProbComp.eval do
          let l1 ← L1.sample n
          let α ← ProbComp.uniform (Fin (C.blocks n) → BitString (F.d n))
          let xs ← OracleComp.pi (svSenderTreeSim (S.fixedGen n) (S.leafEquiv n) (F.otFam.simOTR n)
            l1.delta α l1.uBase l1.vBase)
          let p := svSenderCompress (C.parityCheckMatrixAt n (F.d n)) l1.delta α l1.uBase xs
          D n (L1.encAux n l1.aux, F.R.encodeVOLECorr n p.1,
            List.ofFn fun i => S.encodeSenderView n (p.2 i))) := by
  let sample := F.multiTreeOTSample C L1.wordSample
  let advOT := F.multiTreeWordToOTRecvDist C D
  let advPPRF := F.multiTreeWordToPPRFAdv C L1.wordSample D
  have h1 := hOT sample (isPPTOn_multiTreeOTSample hF hC hL1.wordSample) advOT
    (isPPTOn_multiTreeWordToOTRecvDist hF hC hdepth hD)
  have h2 := hPRG.ggmSelectivePuncturedSecure F.hdouble hF.toSPVOLE.ot.d encUnit advPPRF
    (isPPT_multiTreeWordToPPRFAdv hF hC hdepth hL1.wordSample hD)
  have hneg := negligible_hybrid_endpoints F C (hyb := senderHybGame F C L1.encAux L1.sample D)
    hC.blocks.polynomiallyBounded (h1.add h2) fun n => by
      refine (Game.advantage_hybrid_interval_le (C.blocks n) n
        (senderHybGame F C L1.encAux L1.sample D n)).trans ?_
      rw [← sender_otRecvReal_eq F C L1.encAux L1.sample L1.wordSample L1.eval_wordSample_eq D n,
        ← sender_pprfIdeal_eq F C L1.encAux L1.sample L1.wordSample L1.eval_wordSample_eq
          L1.valid D n]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le) le_rfl
      exact (Game.advantage_triangle _
        ((ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
          j?.elim (PMF.pure false) (senderMidGame F C L1.encAux L1.sample D n)) _).trans
        (add_le_add
          (by dsimp only [sample, advOT]
              rw [sender_otRecvIdeal_eq F C L1.encAux L1.sample L1.wordSample
                L1.eval_wordSample_eq D n])
          (by dsimp only [advPPRF]
              rw [sender_pprfReal_eq F C L1.encAux L1.sample L1.wordSample
                L1.eval_wordSample_eq D n]))
  simpa only [senderHybGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    Game.hybridFamily_zero, Game.hybridFamily_self] using hneg

private noncomputable def recvHybGame
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool) (n k : ℕ) :
    Game :=
  let S := F.toSPVOLEFamily
  (ProbComp.eval (layer1 n)).bind fun l1 =>
    (PMF.uniformOfFintype (Fin (C.blocks n) → BitString (F.d n))).bind fun α =>
      ProbComp.eval (OracleComp.pi (Game.hybridFamily
        (svRecvTreeReal (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) α l1.uBase l1.vBase
          l1.wBase)
        (svRecvTreeSim (S.fixedGen n) (S.leafEquiv n) (F.otFam.simOTS n) l1.delta α l1.uBase
          l1.wBase) k) >>= fun xs =>
        let p := svRecvCompress (S.fixedGen n) (S.leafEquiv n) (C.parityCheckMatrixAt n (F.d n))
          l1.delta α l1.uBase xs
        D n (encAux n l1.aux, F.R.encodeVOLECorr n p.1,
          List.ofFn fun i => S.encodeReceiverView n (p.2 i)))

private noncomputable def recvOTDist
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool) (n : ℕ)
    (j : Fin (C.blocks n)) (l1W : WordLayer1Out) (α : Fin (C.blocks n) → BitString (F.d n))
    (s : BitString n) (p : List Bool × (Fin (F.d n) → BitString n)) : ProbComp Bool :=
  let S := F.toSPVOLEFamily
  svToLayer2OTSenderDist (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) (F.otFam.simOTS n)
    (C.parityCheckMatrixAt n (F.d n)) (F.R.decodeElem n l1W.delta) α
    (F.R.decodeVec n (C.blocks n) l1W.uBase) (F.R.decodeVec n (C.blocks n) l1W.vBase)
    (F.R.decodeVec n (C.blocks n) l1W.wBase) (fun q => D n (l1W.aux, F.R.encodeVOLECorr n q.1,
      List.ofFn fun i => S.encodeReceiverView n (q.2 i))) j s p

private theorem recv_otSenderReal_eq (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (hL1_eq : ∀ n, ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool) (n : ℕ) :
    F.otFam.toBaseOTFamily.sampledOTSenderRealGame (F.multiTreeOTSample C wordLayer1)
        (F.multiTreeWordToOTSenderDist C D) n =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) (recvHybGame F C encAux layer1 D n) := by
  simp only [BaseOTFamily.sampledOTSenderRealGame, multiTreeWordToOTSenderDist,
    F.otFam.toBaseOTFamily.decodeMsgs_ofFn]
  refine eval_multiTreeOT_game_eq F C encAux layer1 wordLayer1 hL1_eq n (F.otFam.ot n).exec
    (fun j l1W α s _ _ r => recvOTDist F C D n j l1W α s (r.senderTranscript, r.chosen)) _
    fun j hj l1 _ α => ?_
  rw [← Game.eval_piSlotDistinguisher_real (j := ⟨j, hj⟩)]
  simp only [recvOTDist, svRecvTreeReal, svToLayer2OTSenderDist, encodeLayer1Out,
    F.R.decodeElem_encodeElem, F.R.decodeVec_encodeVec, bind_assoc, pure_bind]
  exact (spvoleExec_eval_recv_real_eq ..).symm

private theorem recv_otSenderIdeal_eq (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (hL1_eq : ∀ n, ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (hL1_valid : ∀ n l1, l1 ∈ (ProbComp.eval (layer1 n)).support →
      ∀ i, l1.wBase i = l1.uBase i * l1.delta + l1.vBase i)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool) (n : ℕ) :
    F.otFam.toBaseOTFamily.sampledOTSenderIdealGame (F.multiTreeOTSample C wordLayer1)
        (F.multiTreeWordToOTSenderDist C D) n =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => recvHybGame F C encAux layer1 D n (j + 1) := by
  simp only [BaseOTFamily.sampledOTSenderIdealGame, multiTreeWordToOTSenderDist,
    F.otFam.toBaseOTFamily.decodeMsgs_ofFn]
  refine eval_multiTreeOT_game_eq F C encAux layer1 wordLayer1 hL1_eq n
    (fun m _ => F.otFam.simOTS n m)
    (fun j l1W α s m γ trS => recvOTDist F C D n j l1W α s (trS, fun i => m i (γ i))) _
    fun j hj l1 hl1 α => ?_
  rw [← Game.eval_piSlotDistinguisher_ideal (j := ⟨j, hj⟩)]
  simp only [recvOTDist, svRecvTreeSim, svToLayer2OTSenderDist, encodeLayer1Out,
    F.R.decodeElem_encodeElem, F.R.decodeVec_encodeVec, bind_assoc, pure_bind]
  exact (spvoleExec_eval_recv_sim_eq _ _ _ (hL1_valid n l1 hl1 ⟨j, hj⟩) ..).symm

/-- Shared Layer-2 corrupted-receiver hybrid step: given
`F.otFam.toBaseOTFamily.SampledOTSenderInd`, replacing `C.blocks n` real interactive SPVOLE trees
by `spvoleReceiverSim` trees after any valid strict-PPT Layer-1 sampler yields negligible
distinguishing advantage. -/
theorem multiTree_spvole_corruptReceiver_negligible_of_sampledOTSenderInd
    {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient) (hdepth : ∀ n, C.blockDepth n = F.d n)
    (L1 : MultiTreeLayer1 F C) (hL1 : L1.IsEfficient)
    (hOT : F.otFam.toBaseOTFamily.SampledOTSenderInd)
    {D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool}
    (hD : IsPPTOn encMultiTreeRecvInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      let S := F.toSPVOLEFamily
      Game.advantage
        (ProbComp.eval do
          let l1 ← L1.sample n
          let α ← ProbComp.uniform (Fin (C.blocks n) → BitString (F.d n))
          let xs ← OracleComp.pi (svRecvTreeReal (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n)
            α l1.uBase l1.vBase l1.wBase)
          let p := svRecvCompress (S.fixedGen n) (S.leafEquiv n) (C.parityCheckMatrixAt n (F.d n))
            l1.delta α l1.uBase xs
          D n (L1.encAux n l1.aux, F.R.encodeVOLECorr n p.1,
            List.ofFn fun i => S.encodeReceiverView n (p.2 i)))
        (ProbComp.eval do
          let l1 ← L1.sample n
          let α ← ProbComp.uniform (Fin (C.blocks n) → BitString (F.d n))
          let xs ← OracleComp.pi (svRecvTreeSim (S.fixedGen n) (S.leafEquiv n) (F.otFam.simOTS n)
            l1.delta α l1.uBase l1.wBase)
          let p := svRecvCompress (S.fixedGen n) (S.leafEquiv n) (C.parityCheckMatrixAt n (F.d n))
            l1.delta α l1.uBase xs
          D n (L1.encAux n l1.aux, F.R.encodeVOLECorr n p.1,
            List.ofFn fun i => S.encodeReceiverView n (p.2 i))) := by
  let sample := F.multiTreeOTSample C L1.wordSample
  let advOT := F.multiTreeWordToOTSenderDist C D
  have h1 := hOT sample (isPPTOn_multiTreeOTSample hF hC hL1.wordSample) advOT
    (isPPTOn_multiTreeWordToOTSenderDist hF hC hdepth hD)
  have hneg := negligible_hybrid_endpoints F C (hyb := recvHybGame F C L1.encAux L1.sample D)
    hC.blocks.polynomiallyBounded h1 fun n => by
      rw [recv_otSenderReal_eq F C L1.encAux L1.sample L1.wordSample L1.eval_wordSample_eq D n,
        recv_otSenderIdeal_eq F C L1.encAux L1.sample L1.wordSample L1.eval_wordSample_eq
          L1.valid D n]
      exact Game.advantage_hybrid_interval_le (C.blocks n) n
        (recvHybGame F C L1.encAux L1.sample D n)
  simpa only [recvHybGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    Game.hybridFamily_zero, Game.hybridFamily_self] using hneg

end Discharge

/-! ## 4. Growing-Parameter Non-Vacuity Witness -/

section Witness

private noncomputable def witnessExecSPVOLEFam (g : List Bool → List Bool) (len : ℕ → ℕ)
    (hgenLen : ∀ s, (g s).length = len s.length) (hdouble : ∀ n, 2 * n ≤ len n) :
    ExecSPVOLEFamily where
  R := bitVecRingFamilyOf id
  hbitLen _ := rfl
  generator := g
  genLen := len
  hgenLen := hgenLen
  hdouble := hdouble
  otFam :=
    { d := fun _ => 1
      ot := fun _ => idealBaseOTScheme 1 ([] : List Bool) ([] : List Bool)
      simOTS := fun _ _ => pure []
      simOTR := fun _ _ _ => pure []
      wordSimOTS := fun _ _ => pure []
      wordSimOTR := fun _ _ _ => pure []
      eval_wordSimOTS_eq := fun _ _ => rfl
      eval_wordSimOTR_eq := fun _ _ _ => rfl
      wordExec := fun _ ws bs => pure ⟨[],
        [let p := ws.getD 0 ⟨[], []⟩; if bs.getD 0 false then p.m1 else p.m0], []⟩
      eval_wordExec_eq := fun _ m γ => by
        simp only [idealBaseOTScheme, ProbComp.eval_pure, PMF.pure_map]
        refine congrArg PMF.pure (WordBaseOTExecResult.ext rfl ?_ rfl)
        simp only [List.ofFn_succ, List.ofFn_zero, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, Option.getD_some, Equiv.refl_apply]
        cases γ 0 <;> rfl }

private def witnessRingCode : RegularRingCode (bitVecRingFamilyOf id) where
  blocks n := n + 1
  blockDepth _ := 1
  length n := n + 1
  column n _ _ := List.replicate (n + 1) (List.replicate n true)

private noncomputable def witnessLayer1 (g : List Bool → List Bool) (len : ℕ → ℕ)
    (hgenLen : ∀ s, (g s).length = len s.length) (hdouble : ∀ n, 2 * n ≤ len n) :
    MultiTreeLayer1 (witnessExecSPVOLEFam g len hgenLen hdouble) witnessRingCode where
  Aux _ := Unit
  encAux _ _ := []
  sample _ := pure ⟨(), 1, fun _ => 1, fun _ => 0, fun _ => 1⟩
  wordSample n := pure ⟨[], List.replicate n true, List.replicate (n + 1) (List.replicate n true),
    List.replicate (n + 1) (List.replicate n false), List.replicate (n + 1) (List.replicate n true)⟩
  eval_wordSample_eq n := by
    let e : (Fin n → ZMod 2) → List Bool := (bitVecRingFamilyOf id).encodeElem n
    have h1 : e 1 = List.replicate n true := List.ofFn_const n true
    have h0 : e 0 = List.replicate n false := List.ofFn_const n false
    simp only [ProbComp.eval_pure, PMF.pure_map, encodeLayer1Out, BitRingFamily.encodeVec]
    change PMF.pure _ = PMF.pure (WordLayer1Out.mk [] (e 1)
      (List.ofFn fun _ : Fin (n + 1) => e 1) (List.ofFn fun _ : Fin (n + 1) => e 0)
      (List.ofFn fun _ : Fin (n + 1) => e 1))
    rw [h1, h0, List.ofFn_const, List.ofFn_const]
  valid _ _ hl1 _ := by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hl1
    subst hl1
    simp

/-- Growing-parameter non-vacuity witness on `bitVecRingFamilyOf id` + `idealBaseOTScheme`
(`blocks n = n + 1`, `blockDepth n = 1`, `length n = n + 1`) exercising concrete input-reading
strict-PPT distinguishers (`dS`, `dR`),
`multiTree_spvole_corruptSender_negligible_of_sampledOTRecvInd_prg` (conditional on any
length-doubling `PseudorandomGenerator`), and
`multiTree_spvole_corruptReceiver_negligible_of_sampledOTSenderInd` (unconditional). -/
private example :
    let dS : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool :=
      fun _ p => pure ((p.2.1.u.getD 0 []).getD 0 false ^^
        (p.2.2.getD 0 ⟨[], [], [], [], [], [], []⟩).alpha.getD 0 false)
    let dR : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool :=
      fun _ p => pure ((p.2.1.w.getD 0 []).getD 0 false ^^
        (p.2.2.getD 0 ⟨[], [], []⟩).wBase.getD 0 false)
    IsPPTOn encMultiTreeSenderInput encBool (fun p => dS p.1 p.2) ∧
    IsPPTOn encMultiTreeRecvInput encBool (fun p => dR p.1 p.2) ∧
    (∀ (g : List Bool → List Bool) (len : ℕ → ℕ) (hPRG : PseudorandomGenerator g len)
        (hdouble : ∀ n, 2 * n ≤ len n),
      let F := witnessExecSPVOLEFam g len hPRG.length_eq hdouble
      let L1 := witnessLayer1 g len hPRG.length_eq hdouble
      ∀ D, IsPPTOn encMultiTreeSenderInput encBool (fun p => D p.1 p.2) →
        Negligible fun n =>
          Game.advantage (senderHybGame F witnessRingCode L1.encAux L1.sample D n 0)
            (senderHybGame F witnessRingCode L1.encAux L1.sample D n (witnessRingCode.blocks n))) ∧
    (let F := witnessExecSPVOLEFam (fun s => s ++ s) (fun n => 2 * n)
        (fun s => by simp; omega) (fun _ => le_rfl)
      let L1 := witnessLayer1 (fun s => s ++ s) (fun n => 2 * n)
        (fun s => by simp; omega) (fun _ => le_rfl)
      ∀ D, IsPPTOn encMultiTreeRecvInput encBool (fun p => D p.1 p.2) →
        Negligible fun n =>
          Game.advantage (recvHybGame F witnessRingCode L1.encAux L1.sample D n 0)
            (recvHybGame F witnessRingCode L1.encAux L1.sample D n
              (witnessRingCode.blocks n))) := by
  have hC : witnessRingCode.IsEfficient :=
    ⟨bitVecRingFamilyOf_isEfficient (by polytime), by realize_ppt [witnessRingCode],
      by realize_ppt [witnessRingCode], by realize_ppt [witnessRingCode],
      by realize_ppt [witnessRingCode], PolynomiallyBounded.const 2⟩
  have hFOf {g len} (hgl : ∀ s, (g s).length = len s.length) (hd : ∀ n, 2 * n ≤ len n)
      (hg : ComputableInPolyTime g encBits encBits) :
      (witnessExecSPVOLEFam g len hgl hd).IsEfficient :=
    ⟨⟨bitVecRingFamilyOf_isEfficient (by polytime), PolynomiallyBounded.const 2, hg,
      ⟨by realize_ppt [witnessExecSPVOLEFam], by polytime,
        by realize_ppt [witnessExecSPVOLEFam], by realize_ppt [witnessExecSPVOLEFam]⟩⟩,
      by realize_ppt [witnessExecSPVOLEFam]⟩
  refine ⟨by realize_ppt, by realize_ppt,
    fun g len hPRG hdouble D hD => by
      simpa only [senderHybGame, ProbComp.eval_bind, ProbComp.eval_uniform,
        Game.hybridFamily_zero, Game.hybridFamily_self] using
        multiTree_spvole_corruptSender_negligible_of_sampledOTRecvInd_prg
          (hFOf hPRG.length_eq hdouble hPRG.polyTime) hC (fun _ => rfl)
          (witnessLayer1 g len hPRG.length_eq hdouble) ⟨by realize_ppt [witnessLayer1]⟩
          (BaseOTFamily.sampledOTRecvInd_of_ideal _ (fun _ => []) (fun _ => [])
            (fun _ => rfl) (fun _ _ _ => rfl)) hPRG hD,
    fun D hD => by
      simpa only [recvHybGame, ProbComp.eval_bind, ProbComp.eval_uniform,
        Game.hybridFamily_zero, Game.hybridFamily_self] using
        multiTree_spvole_corruptReceiver_negligible_of_sampledOTSenderInd
          (hFOf _ _ (by polytime)) hC (fun _ => rfl)
          (witnessLayer1 (fun s => s ++ s) (fun n => 2 * n)
            (fun s => by simp; omega) (fun _ => le_rfl)) ⟨by realize_ppt [witnessLayer1]⟩
          (BaseOTFamily.sampledOTSenderInd_of_ideal _ (fun _ => []) (fun _ => [])
            (fun _ => rfl) (fun _ _ => rfl)) hD⟩

end Witness

end ExecSPVOLEFamily

end Cslib.Crypto.Protocols.VOLE
