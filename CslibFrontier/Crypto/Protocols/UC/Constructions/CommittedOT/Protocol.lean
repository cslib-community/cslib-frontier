/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Layout
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Unconditional UC Bidirectional Committed-OT Protocol (`comOTHybrid`, `comOTProtocol`)

This module implements the bidirectional committed 1-out-of-2 oblivious transfer protocol
`comOTProtocol cap otCap` in the heterogeneous 3-slot `(fHComAnd, dynFotFwd, dynFotRev)`-hybrid
model (`HetMultiHybridProtocol 3 2`) with zero cryptographic assumptions and zero `fcoin`
dependency (using an inline 3-step Blum coin flip inside `fHComAnd`):

* Slot `0`: `(fHComAnd (comOTExtCap cap otCap)).toProtocol` (bidirectional XOR-homomorphic bit
  commitment with committed-AND proofs).
* Slot `1`: `dynFotFwd := composeDyn (dynPassThrough ...) (fot Bool).toProtocol` (forward `0 → 1`
  dynamic-SID ideal bit OT).
* Slot `2`: `dynFotRev := composeDyn (dynPassThrough ...) ((fot Bool).embedPair 1 0 _).toProtocol`
  (reverse `1 → 0` dynamic-SID ideal bit OT).

Every activation advances at most one fine-grained protocol step (one candidate ROT, one coin flip,
one audit check, one Stage-1 `Δ_{j,k}`, one Stage-2 alignment/wire/gate, or one Beaver step),
giving a constant call budget `comOTHybrid_polyBounded : (comOTHybrid cap otCap).PolyBounded 6` and
`comOTProtocol_polyBounded : (comOTProtocol cap otCap).PolyBounded 55`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.comOTSubIn`, `comOTSubOut`, `comOTSubNetQ`, `comOTSubNetR`,
  `dynFotFwd`, `dynFotRev`, `comOTSubProtocols`: the 3-slot heterogeneous subroutine family.
* `Cslib.Crypto.Protocols.UC.ComOTNetQ`, `ComOTNetR`, `SenderOTData`, `SenderOTPhase`,
  `RecvOTData`, `RecvOTPhase`, `ComOTHybridState`: network ports and strictly isolated party state.
* `Cslib.Crypto.Protocols.UC.comOTHybrid`, `comOTProtocol`: the hybrid and composed protocols.

## Main results

* `Cslib.Crypto.Protocols.UC.dynFotFwd_polyBounded`, `dynFotRev_polyBounded`,
  `comOTSubProtocols_polyBounded`: subroutine call-budget bounds.
* `Cslib.Crypto.Protocols.UC.comOTHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.comOTProtocol_polyBounded`: constant polynomial call-budget bounds.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Section 6.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial

/-! ### 3-slot heterogeneous subroutine family `(fHComAnd, dynFotFwd, dynFotRev)` -/

/-- Party input types of the 3-slot committed-OT subroutine family. -/
abbrev comOTSubIn : Fin 3 → Type
  | 0 => HComAndInput
  | 1 => SubSessionInput ComOTSid (OTInput Bool)
  | 2 => SubSessionInput ComOTSid (OTInput Bool)

/-- Party output types of the 3-slot committed-OT subroutine family. -/
abbrev comOTSubOut : Fin 3 → Type
  | 0 => HComAndOutput
  | 1 => OTOutput Bool
  | 2 => OTOutput Bool

/-- Unrouted network query types of the 3-slot committed-OT subroutine family. -/
abbrev comOTSubNetQ : Fin 3 → Type
  | 0 => HComAndBackdoor
  | 1 => DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
  | 2 => DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor)

/-- Unrouted network reply types of the 3-slot committed-OT subroutine family. -/
abbrev comOTSubNetR : Fin 3 → Type
  | 0 => Option HComAndOutput
  | 1 => Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply
  | 2 => Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply

/-- Forward (`0 → 1`) dynamic-SID `fot Bool` subroutine protocol. -/
@[expose] def dynFotFwd :
    Protocol 2 (SubSessionInput ComOTSid (OTInput Bool)) (OTOutput Bool)
      (DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor))
      (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) :=
  composeDyn (dynPassThrough ComOTSid 2 (OTInput Bool) (OTOutput Bool)) (fot Bool).toProtocol

/-- Reverse (`1 → 0`) dynamic-SID `fot Bool` subroutine protocol via `IdealFunctionality.embedPair`.
-/
@[expose] def dynFotRev :
    Protocol 2 (SubSessionInput ComOTSid (OTInput Bool)) (OTOutput Bool)
      (DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor))
      (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) :=
  composeDyn (dynPassThrough ComOTSid 2 (OTInput Bool) (OTOutput Bool))
    ((fot Bool).embedPair (1 : Fin 2) (0 : Fin 2) (by decide)).toProtocol

/-- The 3-slot heterogeneous subroutine family `(fHComAnd (comOTExtCap cap otCap), dynFotFwd,
dynFotRev)`. -/
@[expose] def comOTSubProtocols (cap otCap : ℕ → ℕ) :
    (j : Fin 3) → Protocol 2 (comOTSubIn j) (comOTSubOut j) (comOTSubNetQ j) (comOTSubNetR j)
  | 0 => (fHComAnd (comOTExtCap cap otCap)).toProtocol
  | 1 => dynFotFwd
  | 2 => dynFotRev

theorem dynFotFwd_polyBounded : dynFotFwd.PolyBounded 2 :=
  composeDyn_dynPassThrough_zero_polyBounded ComOTSid 2 (fot_polyBounded Bool)

theorem dynFotRev_polyBounded : dynFotRev.PolyBounded 2 :=
  composeDyn_dynPassThrough_zero_polyBounded ComOTSid 2
    (IdealFunctionality.embedPair_polyBounded (fot_polyBounded Bool) 1 0 (by decide))

/-- Every slot in `comOTSubProtocols cap otCap` has call budget `≤ 2`. -/
theorem comOTSubProtocols_polyBounded (cap otCap : ℕ → ℕ) (j : Fin 3) :
    (comOTSubProtocols cap otCap j).PolyBounded 2 := by
  fin_cases j
  · exact (fHComAnd_polyBounded (comOTExtCap cap otCap)).mono fun _ => by simp
  · exact dynFotFwd_polyBounded
  · exact dynFotRev_polyBounded

/-! ### Outer network ports and strictly isolated party state -/

/-- Outer network scheduling queries of `comOTHybrid`. -/
inductive ComOTNetQ : Type
  /-- Advance honest `sender`'s current step for committed OT slot `otId`. -/
  | senderStep (sender : Fin 2) (otId : ℕ)
  /-- Deliver receiver's Blum coin-flip share `bit = c^R_{j,k}` to honest `sender`. -/
  | deliverCoinR (sender : Fin 2) (otId : ℕ) (bit : Bool)
  /-- Deliver receiver's committed choice-slot index `slotC` to honest `sender` in Stage 6. -/
  | deliverD (sender : Fin 2) (otId slotC : ℕ)
  /-- Advance honest receiver `1 - sender`'s current step for committed OT slot `otId`. -/
  | recvStep (sender : Fin 2) (otId : ℕ)
  /-- Deliver sender's `(slot0, slot1)` indices to honest receiver `1 - sender` in Stage 6. -/
  | recvFinish (sender : Fin 2) (otId slot0 slot1 : ℕ)
  deriving DecidableEq, Repr

/-- Outer network replies of `comOTHybrid`. -/
inductive ComOTNetR : Type
  /-- Generic acknowledgement. -/
  | ack
  /-- Honest receiver's freshly sampled Blum coin-flip share `c^R_{j,k}`. -/
  | coinR (bit : Option Bool)
  deriving DecidableEq, Repr

/-- Full unrouted network query type of `comOTProtocol`. -/
abbrev ComOTFullNetQ : Type :=
  HetMultiNetQ 3 ComOTNetQ fun j => RoutedNetQ 2 (comOTSubIn j) (comOTSubNetQ j)

/-- Full unrouted network reply type of `comOTProtocol`. -/
abbrev ComOTFullNetR : Type :=
  ComOTNetR ⊕ ((j : Fin 3) × RoutedNetR (comOTSubOut j) (comOTSubNetR j))

/-- Subroutine party-port interface of `comOTHybrid`. -/
abbrev ComOTPartySpec := hetMultiPartySpec 3 2 comOTSubIn comOTSubOut

/-- Local data recorded by an honest sender during one committed OT slot `(sender, otId)`. -/
private structure SenderOTData : Type where
  /-- Sender's committed slot holding `m₀`. -/
  slot0 : ℕ
  /-- Sender's committed slot holding `m₁`. -/
  slot1 : ℕ
  /-- Target receiver slot for `z`. -/
  slotOut : ℕ
  /-- Committed bit `m₀`. -/
  b0 : Bool
  /-- Committed bit `m₁`. -/
  b1 : Bool
  /-- Sampled candidate ROT `a₀` bits indexed by `rotIdx κ j k side`. -/
  a0Bits : ℕ → Bool := fun _ => false
  /-- Sampled candidate ROT `a₁` bits indexed by `rotIdx κ j k side`. -/
  a1Bits : ℕ → Bool := fun _ => false
  /-- Sampled sender Blum coin shares `c^S_{j,k}` indexed by `pairIdx κ j k`. -/
  cSBits : ℕ → Bool := fun _ => false
  /-- Received receiver Blum coin shares `c^R_{j,k}` indexed by `pairIdx κ j k`. -/
  cRBits : ℕ → Bool := fun _ => false
  /-- Opened Stage-1 offsets `Δ_{j,k}` indexed by `pairIdx κ j k`. -/
  deltaBits : ℕ → Bool := fun _ => false
  /-- Opened Stage-2 branch-0 alignment bits `δ_{j,0}` (`j = 0 ↦ false`). -/
  align0 : ℕ → Bool := fun _ => false
  /-- Opened Stage-2 branch-1 alignment bits `δ_{j,1}` (`j = 0 ↦ false`). -/
  align1 : ℕ → Bool := fun _ => false

/-- Phase machine for an honest sender on committed OT slot `(sender, otId)`. -/
private inductive SenderOTPhase : Type
  | idle
  | rotSend (d : SenderOTData) (idx : ℕ)
  | waitRecvRot (d : SenderOTData) (idx : ℕ)
  | coinCommit (d : SenderOTData) (idx : ℕ)
  | waitCoinR (d : SenderOTData) (idx : ℕ)
  | coinOpen (d : SenderOTData) (idx : ℕ)
  | auditVerify (d : SenderOTData) (idx : ℕ)
  | waitDelta (d : SenderOTData) (idx : ℕ)
  | openAlign (d : SenderOTData) (j : ℕ)
  | verifyZ (d : SenderOTData) (j : ℕ)
  | verifyCirc (d : SenderOTData) (g : ℕ)
  | waitD (d : SenderOTData)
  | waitFinal (d : SenderOTData) (slotC : ℕ) (e0 e1 : Bool)
  | done (slotC slotOut : ℕ)
  | aborted

/-- Local data recorded by an honest receiver during one committed OT slot `(sender, otId)`. -/
private structure RecvOTData : Type where
  /-- Receiver's committed slot holding choice bit `c`. -/
  slotC : ℕ
  /-- Target receiver slot for `z`. -/
  slotOut : ℕ
  /-- Committed choice bit `c`. -/
  cBit : Bool
  /-- Sampled candidate ROT choice bits `b_{j,k,side}` indexed by `rotIdx κ j k side`. -/
  bBits : ℕ → Bool := fun _ => false
  /-- Received candidate ROT bits `y_{j,k,side}` indexed by `rotIdx κ j k side`. -/
  yBits : ℕ → Bool := fun _ => false
  /-- Sampled receiver Blum coin shares `c^R_{j,k}` indexed by `pairIdx κ j k`. -/
  cRBits : ℕ → Bool := fun _ => false
  /-- Opened sender Blum coin shares `c^S_{j,k}` indexed by `pairIdx κ j k`. -/
  cSBits : ℕ → Bool := fun _ => false
  /-- Sampled Stage-1 random bit `U`. -/
  uBit : Bool := false
  /-- Opened Stage-1 offsets `Δ_{j,k}` indexed by `pairIdx κ j k`. -/
  deltaBits : ℕ → Bool := fun _ => false
  /-- Committed wire values for `majCircuit κ` (`0..m-1` for `Z_j`, `m+g` for gate `g`). -/
  wireVals : ℕ → Bool := fun _ => false

/-- Phase machine for an honest receiver on committed OT slot `(sender, otId)`. -/
private inductive RecvOTPhase : Type
  | idle
  | rotChoose (d : RecvOTData) (idx : ℕ)
  | rotRecv (d : RecvOTData) (idx : ℕ)
  | waitCoinS (d : RecvOTData) (idx : ℕ)
  | coinSend (d : RecvOTData) (idx : ℕ)
  | auditStep (d : RecvOTData) (idx : ℕ)
  | stage1Init (d : RecvOTData)
  | stage1Delta (d : RecvOTData) (idx : ℕ)
  | stage2Z (d : RecvOTData) (j : ℕ)
  | stage2Circ (d : RecvOTData) (g : ℕ)
  | stage6OpenD (d : RecvOTData)
  | stage6Finish (d : RecvOTData)
  | done (slot0 slot1 slotOut : ℕ) (val : Bool)
  | aborted

/-- Local state of `comOTHybrid cap otCap`. Honest party `0` and party `1` maintain strictly
isolated fields. -/
private structure ComOTHybridState : Type where
  /-- Honest party `p`'s locally recorded committed user bits (`id < cap κ`). -/
  proverBits : Fin 2 → ℕ → Option Bool := fun _ _ => none
  /-- Honest sender `sender`'s public OT submission `(slot0, slot1, slotOut)` for `otId`. -/
  senderAnn : Fin 2 → ℕ → Option ComOTSenderSub := fun _ _ => none
  /-- Honest receiver `1 - sender`'s public OT submission `(slotC, slotOut)` for `otId`. -/
  recvAnn : Fin 2 → ℕ → Option ComOTRecvSub := fun _ _ => none
  /-- Honest receiver `1 - sender`'s published Blum coin shares `c^R_{j,k}` (authenticated wire). -/
  sentCoinR : Fin 2 → ℕ → ℕ → Option Bool := fun _ _ _ => none
  /-- Honest sender `sender`'s per-`otId` phase state. -/
  senderPhase : Fin 2 → ℕ → SenderOTPhase := fun _ _ => .idle
  /-- Honest receiver `1 - sender`'s per-`otId` phase state. -/
  recvPhase : Fin 2 → ℕ → RecvOTPhase := fun _ _ => .idle

/-- Update `proverBits i id := some b`. -/
private def ComOTHybridState.setBit (s : ComOTHybridState) (i : Fin 2) (id : ℕ) (b : Bool) :
    ComOTHybridState :=
  { s with
    proverBits := Function.update s.proverBits i (Function.update (s.proverBits i) id (some b)) }

/-- Update `senderPhase sender otId := ph`. -/
private def ComOTHybridState.setSender (s : ComOTHybridState) (sender : Fin 2) (otId : ℕ)
    (ph : SenderOTPhase) : ComOTHybridState :=
  { s with
    senderPhase :=
      Function.update s.senderPhase sender (Function.update (s.senderPhase sender) otId ph) }

/-- Update `recvPhase sender otId := ph`. -/
private def ComOTHybridState.setRecv (s : ComOTHybridState) (sender : Fin 2) (otId : ℕ)
    (ph : RecvOTPhase) : ComOTHybridState :=
  { s with
    recvPhase := Function.update s.recvPhase sender (Function.update (s.recvPhase sender) otId ph) }

/-- Record honest receiver's published Blum coin share `c^R` at `(sender, otId, idx)`. -/
private def ComOTHybridState.setCoinR (s : ComOTHybridState) (sender : Fin 2) (otId idx : ℕ)
    (b : Bool) : ComOTHybridState :=
  { s with
    sentCoinR := Function.update s.sentCoinR sender
      (Function.update (s.sentCoinR sender) otId
        (Function.update (s.sentCoinR sender otId) idx (some b))) }

/-! ### Subroutine call helpers and step handlers -/

/-- Query slot `0` (`fHComAnd`) on party `p`. -/
private def qHCom (p : Fin 2) (x : HComAndInput) :
    ProbOracleComp ComOTPartySpec (Option HComAndOutput) :=
  ProbOracleComp.query (spec := ComOTPartySpec) ⟨0, p, x⟩

/-- Query the directional dynamic `fot Bool` slot for `sender` (`1` if `sender = 0`, `2` if
`sender = 1`) at dynamic session `sid` on party `p`. -/
private def qOT (sender p : Fin 2) (sid : ComOTSid) (x : OTInput Bool) :
    ProbOracleComp ComOTPartySpec (Option (OTOutput Bool)) :=
  if sender = 0 then
    ProbOracleComp.query (spec := ComOTPartySpec) ⟨1, p, ⟨sid, x⟩⟩
  else
    ProbOracleComp.query (spec := ComOTPartySpec) ⟨2, p, ⟨sid, x⟩⟩

/-- Surviving cut-and-choose side `! (c^S_{j,k} ^^ c^R_{j,k})` from pair tables. -/
private def survSide (κ : ℕ) (cS cR : ℕ → Bool) (j k : ℕ) : Bool :=
  !(cS (pairIdx κ j k) ^^ cR (pairIdx κ j k))

/-- Local XOR `A_{j, branch}` computed from sender's `a0Bits`/`a1Bits`, `surv`, and `delta`. -/
private def senderBlockA (κ : ℕ) (d : SenderOTData) (branch : Bool) (j : ℕ) : Bool :=
  xorRange (fun k =>
    let s := survSide κ d.cSBits d.cRBits j k
    let w := d.deltaBits (pairIdx κ j k) ^^ branch
    let rIdx := rotIdx κ j k s
    if w then d.a1Bits rIdx else d.a0Bits rIdx) (privRep κ)

/-- Local XOR `Y_j` computed from receiver's `yBits` and `surv`. -/
private def recvBlockY (κ : ℕ) (d : RecvOTData) (j : ℕ) : Bool :=
  xorRange (fun k =>
    let s := survSide κ d.cSBits d.cRBits j k
    d.yBits (rotIdx κ j k s)) (privRep κ)

/-- Handle one `ComOTNetQ.senderStep` activation for honest `sender ∉ C`. -/
private def handleSenderStep (c κ : ℕ) (sender : Fin 2) (otId : ℕ) (s : ComOTHybridState) :
    ProbOracleComp ComOTPartySpec (ComOTNetR × ComOTHybridState) :=
  match s.senderPhase sender otId with
  | .rotSend d idx =>
    let ⟨j, k, side⟩ := decodeRot κ idx
    do
      let a0 ← ProbOracleComp.sample unifBool
      let a1 ← ProbOracleComp.sample unifBool
      let _ ← qHCom sender (.commit (a0Slot c κ otId j k side) a0)
      let _ ← qHCom sender (.commit (a1Slot c κ otId j k side) a1)
      let _ ← qOT sender sender ⟨otId, j, k, side⟩ (.send ⟨a0, a1⟩)
      let d' : SenderOTData :=
        { d with a0Bits := Function.update d.a0Bits idx a0,
                 a1Bits := Function.update d.a1Bits idx a1 }
      let next := if idx + 1 < numRots κ then .rotSend d' (idx + 1) else .waitRecvRot d' 0
      return (.ack, s.setSender sender otId next)
  | .waitRecvRot d idx =>
    let ⟨j, k, side⟩ := decodeRot κ idx
    do
      let ob ← qHCom sender (.queryCommit (bSlot c κ otId j k side))
      let oy ← qHCom sender (.queryCommit (ySlot c κ otId j k side))
      if ob == some .aborted || oy == some .aborted then
        return (.ack, s.setSender sender otId .aborted)
      else if ob == some (.committed (bSlot c κ otId j k side)) &&
          oy == some (.committed (ySlot c κ otId j k side)) then
        let next := if idx + 1 < numRots κ then .waitRecvRot d (idx + 1) else .coinCommit d 0
        return (.ack, s.setSender sender otId next)
      else return (.ack, s)
  | .coinCommit d idx =>
    let (j, k) := decodePair κ idx
    do
      let cS ← ProbOracleComp.sample unifBool
      let _ ← qHCom sender (.commit (cSSlot c κ otId j k) cS)
      let d' : SenderOTData := { d with cSBits := Function.update d.cSBits idx cS }
      let next := if idx + 1 < numPairs κ then .coinCommit d' (idx + 1) else .waitCoinR d' 0
      return (.ack, s.setSender sender otId next)
  | .coinOpen d idx =>
    let (j, k) := decodePair κ idx
    let cBit := d.cSBits idx ^^ d.cRBits idx
    do
      let _ ← qHCom sender (.openLin [cSSlot c κ otId j k])
      let _ ← qHCom sender (.openLin [a0Slot c κ otId j k cBit])
      let _ ← qHCom sender (.openLin [a1Slot c κ otId j k cBit])
      let next := if idx + 1 < numPairs κ then .coinOpen d (idx + 1) else .auditVerify d 0
      return (.ack, s.setSender sender otId next)
  | .auditVerify d idx =>
    let (j, k) := decodePair κ idx
    let cBit := d.cSBits idx ^^ d.cRBits idx
    let rIdx := rotIdx κ j k cBit
    do
      let ob ← qHCom sender (.queryOpen [bSlot c κ otId j k cBit])
      let oy ← qHCom sender (.queryOpen [ySlot c κ otId j k cBit])
      if ob == some .aborted || oy == some .aborted then
        return (.ack, s.setSender sender otId .aborted)
      else match ob, oy with
        | some (.openedLin _ bVal), some (.openedLin _ yVal) =>
          let expected := if bVal then d.a1Bits rIdx else d.a0Bits rIdx
          if yVal == expected then
            let next := if idx + 1 < numPairs κ then .auditVerify d (idx + 1) else .waitDelta d 0
            return (.ack, s.setSender sender otId next)
          else return (.ack, s.setSender sender otId .aborted)
        | _, _ => return (.ack, s)
  | .waitDelta d idx =>
    let (j, k) := decodePair κ idx
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    do
      let od ← qHCom sender (.queryOpen [bSlot c κ otId j k sSide, uSlot c κ otId])
      match od with
      | some .aborted => return (.ack, s.setSender sender otId .aborted)
      | some (.openedLin _ deltaVal) =>
        let d' : SenderOTData := { d with deltaBits := Function.update d.deltaBits idx deltaVal }
        let next :=
          if idx + 1 < numPairs κ then .waitDelta d' (idx + 1)
          else if 1 < majWidth κ then .openAlign d' 1
          else .verifyZ d' 0
        return (.ack, s.setSender sender otId next)
      | _ => return (.ack, s)
  | .openAlign d j =>
    let surv := survSide κ d.cSBits d.cRBits
    let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
    let d0 := senderBlockA κ d false j ^^ senderBlockA κ d false 0
    let d1 := senderBlockA κ d true j ^^ senderBlockA κ d true 0
    do
      let _ ← qHCom sender (.openLin (alignList c κ otId surv delta false j))
      let _ ← qHCom sender (.openLin (alignList c κ otId surv delta true j))
      let d' : SenderOTData :=
        { d with align0 := Function.update d.align0 j d0, align1 := Function.update d.align1 j d1 }
      let next := if j + 1 < majWidth κ then .openAlign d' (j + 1) else .verifyZ d' 0
      return (.ack, s.setSender sender otId next)
  | .verifyZ d j =>
    let surv := survSide κ d.cSBits d.cRBits j
    let d0 := d.align0 j
    let d1 := d.align1 j
    do
      let oz ← qHCom sender (.queryCommit (zSlot c κ otId j))
      let oc ← qHCom sender (.queryOpen (zCheckList c κ otId surv j d0 d1))
      if oz == some .aborted || oc == some .aborted then
        return (.ack, s.setSender sender otId .aborted)
      else match oz, oc with
        | some (.committed _), some (.openedLin _ v) =>
          if v == d0 then
            let next := if j + 1 < majWidth κ then .verifyZ d (j + 1) else .verifyCirc d 0
            return (.ack, s.setSender sender otId next)
          else return (.ack, s.setSender sender otId .aborted)
        | _, _ => return (.ack, s)
  | .verifyCirc d g =>
    let circ := majCircuit κ
    match circ.gates[g]? with
    | none => pure (.ack, s.setSender sender otId (.waitD d))
    | some gate =>
      let dstSlot := majWireSlot c κ otId gate.dst
      do
        let oc ← qHCom sender (.queryCommit dstSlot)
        if oc == some .aborted then return (.ack, s.setSender sender otId .aborted)
        else match gate with
          | .xor dst srcs const => do
            let oo ← qHCom sender (.queryOpen (circXorList c κ otId dst srcs))
            if oo == some .aborted then return (.ack, s.setSender sender otId .aborted)
            else match oc, oo with
              | some (.committed _), some (.openedLin _ v) =>
                if v == const then
                  let next := if g + 1 < circ.gates.length then .verifyCirc d (g + 1) else .waitD d
                  return (.ack, s.setSender sender otId next)
                else return (.ack, s.setSender sender otId .aborted)
              | _, _ => return (.ack, s)
          | .and _ a b => do
            let sa := majWireSlot c κ otId a
            let sb := majWireSlot c κ otId b
            let oa ← qHCom sender (.queryAnd sa sb dstSlot)
            if oa == some .aborted then return (.ack, s.setSender sender otId .aborted)
            else if oc == some (.committed dstSlot) &&
                oa == some (.andVerified (1 - sender) sa sb dstSlot) then
              let next := if g + 1 < circ.gates.length then .verifyCirc d (g + 1) else .waitD d
              return (.ack, s.setSender sender otId next)
            else return (.ack, s)
  | .waitFinal d slotC e0 e1 =>
    do
      let oo ← qHCom sender (.queryCommit d.slotOut)
      let ofin ← qHCom sender (.queryOpen (finalCheckList c κ otId d.slotOut slotC e0 e1))
      if oo == some .aborted || ofin == some .aborted then
        return (.ack, s.setSender sender otId .aborted)
      else match oo, ofin with
        | some (.committed _), some (.openedLin _ v) =>
          if v == e0 then return (.ack, s.setSender sender otId (.done slotC d.slotOut))
          else return (.ack, s.setSender sender otId .aborted)
        | _, _ => return (.ack, s)
  | .idle | .waitCoinR _ _ | .waitD _ | .done _ _ | .aborted => pure (.ack, s)

/-- Handle `ComOTNetQ.deliverCoinR` for honest `sender ∉ C`. -/
private def handleDeliverCoinR (C : Finset (Fin 2)) (κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (bit : Bool) (s : ComOTHybridState) :
    ProbOracleComp ComOTPartySpec (ComOTNetR × ComOTHybridState) :=
  match s.senderPhase sender otId with
  | .waitCoinR d idx =>
    let authOk := if (1 - sender) ∈ C then true else s.sentCoinR sender otId idx == some bit
    if authOk then
      let d' : SenderOTData := { d with cRBits := Function.update d.cRBits idx bit }
      let next := if idx + 1 < numPairs κ then .waitCoinR d' (idx + 1) else .coinOpen d' 0
      pure (.ack, s.setSender sender otId next)
    else pure (.ack, s)
  | _ => pure (.ack, s)

/-- Handle `ComOTNetQ.deliverD` for honest `sender ∉ C`. -/
private def handleDeliverD (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId slotC : ℕ)
    (s : ComOTHybridState) : ProbOracleComp ComOTPartySpec (ComOTNetR × ComOTHybridState) :=
  match s.senderPhase sender otId with
  | .waitD d =>
    let authOk :=
      if (1 - sender) ∈ C then true else s.recvAnn sender otId == some ⟨slotC, d.slotOut⟩
    if slotC < c && authOk then do
      let oc ← qHCom sender (.queryCommit slotC)
      let od ← qHCom sender (.queryOpen (dOpenList c κ otId slotC))
      if oc == some .aborted || od == some .aborted then
        return (.ack, s.setSender sender otId .aborted)
      else match oc, od with
        | some (.committed _), some (.openedLin _ dBit) =>
          let surv0 := survSide κ d.cSBits d.cRBits 0
          let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
          let _ ← qHCom sender (.openLin (eOpenList c κ otId surv0 delta0 dBit d.slot0))
          let _ ← qHCom sender (.openLin (eOpenList c κ otId surv0 delta0 (!dBit) d.slot1))
          let e0 := senderBlockA κ d dBit 0 ^^ d.b0
          let e1 := senderBlockA κ d (!dBit) 0 ^^ d.b1
          return (.ack, s.setSender sender otId (.waitFinal d slotC e0 e1))
        | _, _ => return (.ack, s)
    else pure (.ack, s)
  | _ => pure (.ack, s)

/-- Handle one `ComOTNetQ.recvStep` activation for honest receiver `r = 1 - sender ∉ C`. -/
private def handleRecvStep (c κ : ℕ) (sender : Fin 2) (otId : ℕ) (s : ComOTHybridState) :
    ProbOracleComp ComOTPartySpec (ComOTNetR × ComOTHybridState) :=
  let r := 1 - sender
  match s.recvPhase sender otId with
  | .rotChoose d idx =>
    let ⟨j, k, side⟩ := decodeRot κ idx
    do
      let b ← ProbOracleComp.sample unifBool
      let _ ← qHCom r (.commit (bSlot c κ otId j k side) b)
      let _ ← qOT sender r ⟨otId, j, k, side⟩ (.choose b)
      let d' : RecvOTData := { d with bBits := Function.update d.bBits idx b }
      let next := if idx + 1 < numRots κ then .rotChoose d' (idx + 1) else .rotRecv d' 0
      return (.ack, s.setRecv sender otId next)
  | .rotRecv d idx =>
    let ⟨j, k, side⟩ := decodeRot κ idx
    do
      let oa0 ← qHCom r (.queryCommit (a0Slot c κ otId j k side))
      let oa1 ← qHCom r (.queryCommit (a1Slot c κ otId j k side))
      let oot ← qOT sender r ⟨otId, j, k, side⟩ .query
      if oa0 == some .aborted || oa1 == some .aborted || oot == some .aborted then
        return (.ack, s.setRecv sender otId .aborted)
      else match oa0, oa1, oot with
        | some (.committed _), some (.committed _), some (.delivered yVal) =>
          let _ ← qHCom r (.commit (ySlot c κ otId j k side) yVal)
          let d' : RecvOTData := { d with yBits := Function.update d.yBits idx yVal }
          let next := if idx + 1 < numRots κ then .rotRecv d' (idx + 1) else .waitCoinS d' 0
          return (.ack, s.setRecv sender otId next)
        | _, _, _ => return (.ack, s)
  | .waitCoinS d idx =>
    let (j, k) := decodePair κ idx
    do
      let oc ← qHCom r (.queryCommit (cSSlot c κ otId j k))
      match oc with
      | some .aborted => return (.ack, s.setRecv sender otId .aborted)
      | some (.committed _) =>
        let next := if idx + 1 < numPairs κ then .waitCoinS d (idx + 1) else .coinSend d 0
        return (.ack, s.setRecv sender otId next)
      | _ => return (.ack, s)
  | .coinSend d idx =>
    do
      let cR ← ProbOracleComp.sample unifBool
      let d' : RecvOTData := { d with cRBits := Function.update d.cRBits idx cR }
      let next := if idx + 1 < numPairs κ then .coinSend d' (idx + 1) else .auditStep d' 0
      return (.coinR (some cR), (s.setCoinR sender otId idx cR).setRecv sender otId next)
  | .auditStep d idx =>
    let (j, k) := decodePair κ idx
    do
      let ocs ← qHCom r (.queryOpen [cSSlot c κ otId j k])
      match ocs with
      | some .aborted => return (.ack, s.setRecv sender otId .aborted)
      | some (.openedLin _ cSVal) =>
        let cBit := cSVal ^^ d.cRBits idx
        let oa0 ← qHCom r (.queryOpen [a0Slot c κ otId j k cBit])
        let oa1 ← qHCom r (.queryOpen [a1Slot c κ otId j k cBit])
        if oa0 == some .aborted || oa1 == some .aborted then
          return (.ack, s.setRecv sender otId .aborted)
        else match oa0, oa1 with
          | some (.openedLin _ a0Val), some (.openedLin _ a1Val) =>
            let _ ← qHCom r (.openLin [bSlot c κ otId j k cBit])
            let _ ← qHCom r (.openLin [ySlot c κ otId j k cBit])
            let rIdx := rotIdx κ j k cBit
            let expected := if d.bBits rIdx then a1Val else a0Val
            if d.yBits rIdx == expected then
              let d' : RecvOTData := { d with cSBits := Function.update d.cSBits idx cSVal }
              let next := if idx + 1 < numPairs κ then .auditStep d' (idx + 1) else .stage1Init d'
              return (.ack, s.setRecv sender otId next)
            else return (.ack, s.setRecv sender otId .aborted)
          | _, _ => return (.ack, s)
      | _ => return (.ack, s)
  | .stage1Init d =>
    do
      let u ← ProbOracleComp.sample unifBool
      let _ ← qHCom r (.commit (uSlot c κ otId) u)
      let d' : RecvOTData := { d with uBit := u }
      return (.ack, s.setRecv sender otId (.stage1Delta d' 0))
  | .stage1Delta d idx =>
    let (j, k) := decodePair κ idx
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let rIdx := rotIdx κ j k sSide
    do
      let _ ← qHCom r (.openLin [bSlot c κ otId j k sSide, uSlot c κ otId])
      let d' : RecvOTData :=
        { d with deltaBits := Function.update d.deltaBits idx (d.bBits rIdx ^^ d.uBit) }
      let next := if idx + 1 < numPairs κ then .stage1Delta d' (idx + 1) else .stage2Z d' 0
      return (.ack, s.setRecv sender otId next)
  | .stage2Z d j =>
    let surv := survSide κ d.cSBits d.cRBits
    let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
    if j = 0 then do
      let zVal := recvBlockY κ d 0
      let _ ← qHCom r (.commit (zSlot c κ otId 0) zVal)
      let _ ← qHCom r (.openLin (zCheckList c κ otId (surv 0) 0 false false))
      let d' : RecvOTData := { d with wireVals := Function.update d.wireVals 0 zVal }
      let next := if 1 < majWidth κ then .stage2Z d' 1 else .stage2Circ d' 0
      return (.ack, s.setRecv sender otId next)
    else do
      let od0 ← qHCom r (.queryOpen (alignList c κ otId surv delta false j))
      let od1 ← qHCom r (.queryOpen (alignList c κ otId surv delta true j))
      if od0 == some .aborted || od1 == some .aborted then
        return (.ack, s.setRecv sender otId .aborted)
      else match od0, od1 with
        | some (.openedLin _ d0), some (.openedLin _ d1) =>
          let zVal := recvBlockY κ d j ^^ if d.uBit then d1 else d0
          let _ ← qHCom r (.commit (zSlot c κ otId j) zVal)
          let _ ← qHCom r (.openLin (zCheckList c κ otId (surv j) j d0 d1))
          let d' : RecvOTData := { d with wireVals := Function.update d.wireVals j zVal }
          let next := if j + 1 < majWidth κ then .stage2Z d' (j + 1) else .stage2Circ d' 0
          return (.ack, s.setRecv sender otId next)
        | _, _ => return (.ack, s)
  | .stage2Circ d g =>
    let circ := majCircuit κ
    match circ.gates[g]? with
    | none => pure (.ack, s.setRecv sender otId (.stage6OpenD d))
    | some gate =>
      let val := evalMajGate d.wireVals gate
      let dstSlot := majWireSlot c κ otId gate.dst
      do
        let _ ← qHCom r (.commit dstSlot val)
        let _ ← match gate with
          | .xor dst srcs _ => qHCom r (.openLin (circXorList c κ otId dst srcs))
          | .and _ a b =>
            qHCom r (.proveAnd (majWireSlot c κ otId a) (majWireSlot c κ otId b) dstSlot)
        let d' : RecvOTData := { d with wireVals := Function.update d.wireVals gate.dst val }
        let next := if g + 1 < circ.gates.length then .stage2Circ d' (g + 1) else .stage6OpenD d'
        return (.ack, s.setRecv sender otId next)
  | .stage6OpenD d =>
    do
      let _ ← qHCom r (.openLin (dOpenList c κ otId d.slotC))
      return (.ack, s.setRecv sender otId (.stage6Finish d))
  | .idle | .stage6Finish _ | .done _ _ _ _ | .aborted => pure (.ack, s)

/-- Handle `ComOTNetQ.recvFinish` for honest receiver `r = 1 - sender ∉ C`. -/
private def handleRecvFinish (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2)
    (otId slot0 slot1 : ℕ) (s : ComOTHybridState) :
    ProbOracleComp ComOTPartySpec (ComOTNetR × ComOTHybridState) :=
  let r := 1 - sender
  match s.recvPhase sender otId with
  | .stage6Finish d =>
    let authOk :=
      if sender ∈ C then true else s.senderAnn sender otId == some ⟨slot0, slot1, d.slotOut⟩
    if slot0 < c && slot1 < c && authOk then
      let dBit := d.uBit ^^ d.cBit
      let surv0 := survSide κ d.cSBits d.cRBits 0
      let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
      do
        let o0 ← qHCom r (.queryCommit slot0)
        let o1 ← qHCom r (.queryCommit slot1)
        let oe0 ← qHCom r (.queryOpen (eOpenList c κ otId surv0 delta0 dBit slot0))
        let oe1 ← qHCom r (.queryOpen (eOpenList c κ otId surv0 delta0 (!dBit) slot1))
        if o0 == some .aborted || o1 == some .aborted ||
            oe0 == some .aborted || oe1 == some .aborted then
          return (.ack, s.setRecv sender otId .aborted)
        else match o0, o1, oe0, oe1 with
          | some (.committed _), some (.committed _),
              some (.openedLin _ e0), some (.openedLin _ e1) =>
            let wBit := d.wireVals (majCircuit κ).outWire
            let z := wBit ^^ if d.cBit then e1 else e0
            let s1 ← if (s.proverBits r d.slotOut).isNone then
                (do
                  let _ ← qHCom r (.commit d.slotOut z)
                  pure (s.setBit r d.slotOut z))
              else pure s
            let _ ← qHCom r (.openLin (finalCheckList c κ otId d.slotOut d.slotC e0 e1))
            return (.ack, s1.setRecv sender otId (.done slot0 slot1 d.slotOut z))
          | _, _, _, _ => return (.ack, s)
    else pure (.ack, s)
  | _ => pure (.ack, s)

/-- Handle an honest party input `x : ComOTInput` in `comOTHybrid`. -/
private def handlePartyInput (c oc sentinel : ℕ) (i : Fin 2) (x : ComOTInput)
    (s : ComOTHybridState) :
    ProbOracleComp ComOTPartySpec (Option ComOTOutput × ComOTHybridState) :=
  match x with
  | .commit id b =>
    if id < c && (s.proverBits i id).isNone then do
      let _ ← qHCom i (.commit id b)
      return (none, s.setBit i id b)
    else pure (none, s)
  | .openLin ids =>
    if ids.all (· < c) then do
      let _ ← qHCom i (.openLin ids)
      return (none, s)
    else pure (none, s)
  | .queryCommit id => do
    let out ← qHCom i (.queryCommit (if id < c then id else sentinel))
    return (out.map HComAndOutput.toComOT, s)
  | .queryOpen ids => do
    let out ← if ids.all (· < c) then qHCom i (.queryOpen ids)
      else qHCom i (.queryCommit sentinel)
    return (out.map HComAndOutput.toComOT, s)
  | .proveAnd idA idB idD =>
    if idA < c && idB < c && idD < c then do
      let _ ← qHCom i (.proveAnd idA idB idD)
      return (none, s)
    else pure (none, s)
  | .queryAnd idA idB idD => do
    let out ← if idA < c && idB < c && idD < c then qHCom i (.queryAnd idA idB idD)
      else qHCom i (.queryCommit sentinel)
    return (out.map HComAndOutput.toComOT, s)
  | .comOTSend otId slot0 slot1 slotOut =>
    if otId < oc && slot0 < c && slot1 < c && slotOut < c then
      match s.senderPhase i otId, s.proverBits i slot0, s.proverBits i slot1 with
      | .idle, some b0, some b1 =>
        let d : SenderOTData := { slot0, slot1, slotOut, b0, b1 }
        let s1 := { s with
          senderAnn := Function.update s.senderAnn i
            (Function.update (s.senderAnn i) otId (some ⟨slot0, slot1, slotOut⟩)) }
        pure (none, s1.setSender i otId (.rotSend d 0))
      | _, _, _ => pure (none, s)
    else pure (none, s)
  | .comOTRecv otId slotC slotOut =>
    let sender := 1 - i
    if otId < oc && slotC < c && slotOut < c then
      match s.recvPhase sender otId, s.proverBits i slotC with
      | .idle, some cBit =>
        let d : RecvOTData := { slotC, slotOut, cBit }
        let s1 := { s with
          recvAnn := Function.update s.recvAnn sender
            (Function.update (s.recvAnn sender) otId (some ⟨slotC, slotOut⟩)) }
        pure (none, s1.setRecv sender otId (.rotChoose d 0))
      | _, _ => pure (none, s)
    else pure (none, s)
  | .queryOT sender otId =>
    if i = sender then
      match s.senderPhase sender otId with
      | .done slotC slotOut => pure (some (.otSenderDone otId slotC slotOut), s)
      | .aborted => pure (some .aborted, s)
      | _ => pure (none, s)
    else
      match s.recvPhase sender otId with
      | .done slot0 slot1 slotOut val =>
        pure (some (.otRecvDone sender otId slot0 slot1 slotOut val), s)
      | .aborted => pure (some .aborted, s)
      | _ => pure (none, s)

/-! ### Hybrid and composed protocols -/

/-- Unconditional bidirectional committed 1-out-of-2 OT hybrid protocol in the 3-slot
`(fHComAnd (comOTExtCap cap otCap), dynFotFwd, dynFotRev)`-hybrid model. -/
def comOTHybrid (cap otCap : ℕ → ℕ) :
    HetMultiHybridProtocol 3 2 ComOTInput ComOTOutput ComOTNetQ ComOTNetR
      comOTSubIn comOTSubOut :=
  fun κ C =>
    let c := cap κ
    let oc := otCap κ
    let sentinel := comOTExtCap cap otCap κ
    { State := ComOTHybridState
      init := pure {}
      handle q s := match q with
        | .inl (i, x) =>
          if i ∈ C then pure (none, s) else handlePartyInput c oc sentinel i x s
        | .inr (.senderStep sender otId) =>
          if sender ∈ C then pure (.ack, s) else handleSenderStep c κ sender otId s
        | .inr (.deliverCoinR sender otId bit) =>
          if sender ∈ C then pure (.ack, s) else handleDeliverCoinR C κ sender otId bit s
        | .inr (.deliverD sender otId slotC) =>
          if sender ∈ C then pure (.ack, s) else handleDeliverD C c κ sender otId slotC s
        | .inr (.recvStep sender otId) =>
          if (1 - sender) ∈ C then pure (.ack, s) else handleRecvStep c κ sender otId s
        | .inr (.recvFinish sender otId slot0 slot1) =>
          if (1 - sender) ∈ C then pure (.ack, s)
          else handleRecvFinish C c κ sender otId slot0 slot1 s }

/-- Composed bidirectional committed-OT protocol `composeHetFamily (comOTHybrid cap otCap)
(comOTSubProtocols cap otCap)`. Slot `0` (`fHComAnd`) can be replaced modularly via
`Emulates.composeHetFamily`. -/
@[expose] def comOTProtocol (cap otCap : ℕ → ℕ) :
    Protocol 2 ComOTInput ComOTOutput ComOTFullNetQ ComOTFullNetR :=
  composeHetFamily (comOTHybrid cap otCap) (comOTSubProtocols cap otCap)

/-! ### Constant polynomial call-budget bounds -/

private theorem qb_ite {ι : Type} {spec : OracleSpec ι} {α : Type} {n : ℕ}
    (c : Prop) [Decidable c] {p q : OracleComp spec α}
    (hp : OracleComp.IsQueryBounded p n) (hq : OracleComp.IsQueryBounded q n) :
    OracleComp.IsQueryBounded (if c then p else q) n := by
  split_ifs <;> assumption

private theorem qb_qHCom (p : Fin 2) (x : HComAndInput) :
    OracleComp.IsQueryBounded (qHCom p x) 1 :=
  OracleComp.IsCostBounded.query _

private theorem qb_qOT (sender p : Fin 2) (sid : ComOTSid) (x : OTInput Bool) :
    OracleComp.IsQueryBounded (qOT sender p sid x) 1 := by
  by_cases h : sender = 0
  · simp only [qOT, h, ↓reduceIte]; exact OracleComp.IsCostBounded.query _
  · simp only [qOT, h, ↓reduceIte]; exact OracleComp.IsCostBounded.query _

private theorem qb_unif :
    OracleComp.IsQueryBounded (ProbOracleComp.sample unifBool : ProbOracleComp ComOTPartySpec Bool)
      1 :=
  Machine.isQueryBounded_sample unifBool_isQueryBounded

private theorem qb_handleSenderStep (c κ : ℕ) (sender : Fin 2) (otId : ℕ) (s : ComOTHybridState) :
    OracleComp.IsQueryBounded (handleSenderStep c κ sender otId s) 6 := by
  dsimp only [handleSenderStep]
  cases s.senderPhase sender otId with
  | rotSend d idx =>
    refine (qb_unif.bind fun _ => qb_unif.bind fun _ =>
      (qb_qHCom ..).bind fun _ => (qb_qHCom ..).bind fun _ =>
        (qb_qOT ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | waitRecvRot d idx =>
    refine ((qb_qHCom ..).bind fun _ => (qb_qHCom ..).bind fun _ =>
      qb_ite _ (OracleComp.IsCostBounded.pure _ 0)
        (qb_ite _ (OracleComp.IsCostBounded.pure _ 0)
          (OracleComp.IsCostBounded.pure _ 0))).mono (by omega)
  | coinCommit d idx =>
    refine (qb_unif.bind fun _ => (qb_qHCom ..).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | coinOpen d idx =>
    refine ((qb_qHCom ..).bind fun _ => (qb_qHCom ..).bind fun _ =>
      (qb_qHCom ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | auditVerify d idx | verifyZ d j | waitFinal d slotC e0 e1 =>
    refine ((qb_qHCom ..).bind fun ob => (qb_qHCom ..).bind fun oy =>
      qb_ite _ (OracleComp.IsCostBounded.pure _ 0) (by
        rcases ob with _ | (_ | _ | _ | _) <;> rcases oy with _ | (_ | _ | _ | _) <;>
          dsimp only <;>
          first | exact qb_ite _ (OracleComp.IsCostBounded.pure _ 0)
                    (OracleComp.IsCostBounded.pure _ 0)
                | exact OracleComp.IsCostBounded.pure _ 0)).mono (by omega)
  | waitDelta d idx =>
    refine ((qb_qHCom ..).bind fun od => by
      rcases od with _ | (_ | _ | _ | _) <;> dsimp only <;>
        exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | openAlign d j =>
    refine ((qb_qHCom ..).bind fun _ => (qb_qHCom ..).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | verifyCirc d g =>
    dsimp only
    cases (majCircuit κ).gates[g]? with
    | none => exact OracleComp.IsCostBounded.pure _ 6
    | some gate =>
      dsimp only
      refine ((qb_qHCom ..).bind fun oc => qb_ite _ (OracleComp.IsCostBounded.pure _ 1) (by
        cases gate with
        | xor dst srcs const =>
          refine (qb_qHCom ..).bind fun oo => qb_ite _ (OracleComp.IsCostBounded.pure _ 0) (by
            rcases oc with _ | (_ | _ | _ | _) <;> rcases oo with _ | (_ | _ | _ | _) <;>
              dsimp only <;>
              first | exact qb_ite _ (OracleComp.IsCostBounded.pure _ 0)
                        (OracleComp.IsCostBounded.pure _ 0)
                    | exact OracleComp.IsCostBounded.pure _ 0)
        | and _ a b =>
          refine (qb_qHCom ..).bind fun _ =>
            qb_ite _ (OracleComp.IsCostBounded.pure _ 0)
              (qb_ite _ (OracleComp.IsCostBounded.pure _ 0)
                (OracleComp.IsCostBounded.pure _ 0)))).mono (by omega)
  | idle | waitCoinR _ _ | waitD _ | done _ _ | aborted => exact OracleComp.IsCostBounded.pure _ 6

private theorem qb_handleRecvStep (c κ : ℕ) (sender : Fin 2) (otId : ℕ) (s : ComOTHybridState) :
    OracleComp.IsQueryBounded (handleRecvStep c κ sender otId s) 6 := by
  dsimp only [handleRecvStep]
  cases s.recvPhase sender otId with
  | rotChoose d idx =>
    refine (qb_unif.bind fun _ => (qb_qHCom ..).bind fun _ =>
      (qb_qOT ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | rotRecv d idx =>
    refine ((qb_qHCom ..).bind fun oa0 => (qb_qHCom ..).bind fun oa1 =>
      (qb_qOT ..).bind fun oot => qb_ite _ (OracleComp.IsCostBounded.pure _ 1) (by
        rcases oa0 with _ | (_ | _ | _ | _) <;> rcases oa1 with _ | (_ | _ | _ | _) <;>
          rcases oot with _ | (_ | _) <;> dsimp only <;>
          first | exact (qb_qHCom ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0
                | exact OracleComp.IsCostBounded.pure _ 1)).mono (by omega)
  | waitCoinS d idx =>
    refine ((qb_qHCom ..).bind fun oc => by
      rcases oc with _ | (_ | _ | _ | _) <;> dsimp only <;>
        exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | coinSend d idx =>
    refine (qb_unif.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | auditStep d idx =>
    refine ((qb_qHCom ..).bind fun ocs => by
      rcases ocs with _ | (_ | _ | _ | _) <;> dsimp only <;>
        try exact OracleComp.IsCostBounded.pure _ 4
      refine (qb_qHCom ..).bind fun oa0 => (qb_qHCom ..).bind fun oa1 =>
        qb_ite _ (OracleComp.IsCostBounded.pure _ 2) (by
          rcases oa0 with _ | (_ | _ | _ | _) <;> rcases oa1 with _ | (_ | _ | _ | _) <;>
            dsimp only <;>
            first
            | exact (qb_qHCom ..).bind fun _ => (qb_qHCom ..).bind fun _ =>
                qb_ite _ (OracleComp.IsCostBounded.pure _ 0) (OracleComp.IsCostBounded.pure _ 0)
            | exact OracleComp.IsCostBounded.pure _ 2)).mono (by omega)
  | stage1Init d =>
    refine (qb_unif.bind fun _ => (qb_qHCom ..).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | stage1Delta d idx | stage6OpenD d =>
    refine ((qb_qHCom ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | stage2Z d j =>
    refine qb_ite _
      (((qb_qHCom ..).bind fun _ => (qb_qHCom ..).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega))
      (((qb_qHCom ..).bind fun od0 => (qb_qHCom ..).bind fun od1 =>
        qb_ite _ (OracleComp.IsCostBounded.pure _ 2) (by
          rcases od0 with _ | (_ | _ | _ | _) <;> rcases od1 with _ | (_ | _ | _ | _) <;>
            dsimp only <;>
            first
            | exact (qb_qHCom ..).bind fun _ => (qb_qHCom ..).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0
            | exact OracleComp.IsCostBounded.pure _ 2)).mono (by omega))
  | stage2Circ d g =>
    dsimp only
    cases (majCircuit κ).gates[g]? with
    | none => exact OracleComp.IsCostBounded.pure _ 6
    | some gate =>
      dsimp only
      refine ((qb_qHCom ..).bind fun _ =>
        (by
          cases gate with
          | xor _ _ _ => exact (qb_qHCom ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0
          | and _ _ _ => exact (qb_qHCom ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0 :
          OracleComp.IsQueryBounded _ 1)).mono (by omega)
  | idle | stage6Finish _ | done _ _ _ _ | aborted => exact OracleComp.IsCostBounded.pure _ 6

private theorem qb_handleRecvFinish (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2)
    (otId slot0 slot1 : ℕ) (s : ComOTHybridState) :
    OracleComp.IsQueryBounded (handleRecvFinish C c κ sender otId slot0 slot1 s) 6 := by
  dsimp only [handleRecvFinish]
  cases s.recvPhase sender otId with
  | stage6Finish d =>
    refine qb_ite _ ?_ (OracleComp.IsCostBounded.pure _ 6)
    refine ((qb_qHCom ..).bind fun o0 => (qb_qHCom ..).bind fun o1 =>
      (qb_qHCom ..).bind fun oe0 => (qb_qHCom ..).bind fun oe1 =>
        qb_ite _ (OracleComp.IsCostBounded.pure _ 2) (by
          rcases o0 with _ | (_ | _ | _ | _) <;> rcases o1 with _ | (_ | _ | _ | _) <;>
            rcases oe0 with _ | (_ | _ | _ | _) <;> rcases oe1 with _ | (_ | _ | _ | _) <;>
            dsimp only <;>
            first
            | exact qb_ite (n := 2) _
                ((((qb_qHCom ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
                  (qb_qHCom ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega))
                (((OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
                  (qb_qHCom ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega))
            | exact OracleComp.IsCostBounded.pure _ 2)).mono (by omega)
  | _ => exact OracleComp.IsCostBounded.pure _ 6

/-- Every activation of `comOTHybrid cap otCap` makes at most `6` calls (independent of `κ`). -/
theorem comOTHybrid_polyBounded (cap otCap : ℕ → ℕ) :
    (comOTHybrid cap otCap).PolyBounded 6 := fun κ C => by
  have hev : (6 : Polynomial ℕ).eval κ = 6 := by simp
  rw [hev]
  refine ⟨OracleComp.IsCostBounded.pure _ 6, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | nq
  · dsimp only [comOTHybrid, StateT.run]
    refine qb_ite _ (OracleComp.IsCostBounded.pure _ 6) ?_
    dsimp only [handlePartyInput]
    cases x with
    | commit _ _ | openLin _ | proveAnd _ _ _ =>
      exact qb_ite _
        (((qb_qHCom ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega))
        (OracleComp.IsCostBounded.pure _ 6)
    | queryCommit _ =>
      exact ((qb_qHCom ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | queryOpen _ | queryAnd _ _ _ =>
      exact qb_ite _
        (((qb_qHCom ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega))
        (((qb_qHCom ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega))
    | comOTSend _ _ _ _ =>
      refine qb_ite _ ?_ (OracleComp.IsCostBounded.pure _ 6)
      cases s.senderPhase i _ <;> try exact OracleComp.IsCostBounded.pure _ 6
      cases s.proverBits i _ <;> try exact OracleComp.IsCostBounded.pure _ 6
      cases s.proverBits i _ <;> exact OracleComp.IsCostBounded.pure _ 6
    | comOTRecv _ _ _ =>
      refine qb_ite _ ?_ (OracleComp.IsCostBounded.pure _ 6)
      cases s.recvPhase (1 - i) _ <;> try exact OracleComp.IsCostBounded.pure _ 6
      cases s.proverBits i _ <;> exact OracleComp.IsCostBounded.pure _ 6
    | queryOT sender otId =>
      refine qb_ite _ ?_ ?_
      · cases s.senderPhase sender otId <;> exact OracleComp.IsCostBounded.pure _ 6
      · cases s.recvPhase sender otId <;> exact OracleComp.IsCostBounded.pure _ 6
  · cases nq with
    | senderStep sender otId =>
      dsimp only [comOTHybrid, StateT.run]
      exact qb_ite _ (OracleComp.IsCostBounded.pure _ 6)
        (qb_handleSenderStep (cap κ) κ sender otId s)
    | deliverCoinR sender otId bit =>
      dsimp only [comOTHybrid, StateT.run]
      refine qb_ite _ (OracleComp.IsCostBounded.pure _ 6) ?_
      dsimp only [handleDeliverCoinR]
      cases s.senderPhase sender otId <;>
        first | exact qb_ite _ (OracleComp.IsCostBounded.pure _ 6)
                  (OracleComp.IsCostBounded.pure _ 6)
              | exact OracleComp.IsCostBounded.pure _ 6
    | deliverD sender otId slotC =>
      dsimp only [comOTHybrid, StateT.run]
      refine qb_ite _ (OracleComp.IsCostBounded.pure _ 6) ?_
      dsimp only [handleDeliverD]
      cases s.senderPhase sender otId with
      | waitD d =>
        refine qb_ite _ ?_ (OracleComp.IsCostBounded.pure _ 6)
        refine ((qb_qHCom ..).bind fun oc => (qb_qHCom ..).bind fun od =>
          qb_ite _ (OracleComp.IsCostBounded.pure _ 2) (by
            rcases oc with _ | (_ | _ | _ | _) <;> rcases od with _ | (_ | _ | _ | _) <;>
              dsimp only <;>
              first
              | exact (qb_qHCom ..).bind fun _ => (qb_qHCom ..).bind fun _ =>
                  OracleComp.IsCostBounded.pure _ 0
              | exact OracleComp.IsCostBounded.pure _ 2)).mono (by omega)
      | _ => exact OracleComp.IsCostBounded.pure _ 6
    | recvStep sender otId =>
      dsimp only [comOTHybrid, StateT.run]
      exact qb_ite _ (OracleComp.IsCostBounded.pure _ 6) (qb_handleRecvStep (cap κ) κ sender otId s)
    | recvFinish sender otId slot0 slot1 =>
      dsimp only [comOTHybrid, StateT.run]
      exact qb_ite _ (OracleComp.IsCostBounded.pure _ 6)
        (qb_handleRecvFinish C (cap κ) κ sender otId slot0 slot1 s)

/-- `comOTProtocol cap otCap` has constant polynomial call budget `55`. -/
theorem comOTProtocol_polyBounded (cap otCap : ℕ → ℕ) :
    (comOTProtocol cap otCap).PolyBounded 55 :=
  (composeHetFamily_polyBounded (comOTHybrid_polyBounded cap otCap)
    (comOTSubProtocols_polyBounded cap otCap)).mono fun κ => by
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]

end Cslib.Crypto.Protocols.UC
