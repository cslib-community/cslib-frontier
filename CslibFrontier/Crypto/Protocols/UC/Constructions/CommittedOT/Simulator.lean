/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Straight-Line Black-Box Simulator for Committed OT (`comOTSim`)

This module defines the unified straight-line black-box simulator `comOTSim cap otCap` for the
dummy adversary of `comOTProtocol cap otCap` against `fComOT cap otCap`, covering every static
corruption set `C : Finset (Fin 2)` with constant call budget `comOTSim_polyBounded` (`≤ 6` calls
per activation).

## Simulation strategy

* **Internal copies of subroutines:** `comOTSim` maintains an internal `HComAndState` at extended
  capacity `comOTExtCap cap otCap κ` (forwarding user-domain `< cap κ` commits, openings, AND
  proofs, deliveries, and aborts to `fComOT`) and lazy `OTState Bool` tables for forward (`0 → 1`)
  and reverse (`1 → 0`) dynamic `fot Bool` sessions.
* **Lazy deferred honest bits:** honest sender's candidate ROT bits `a_{j,k,side,β}` are left
  deferred (`none`) until either observed via `fot` delivery (for corrupt receiver `r ∈ C`) or
  opened at `coinOpen` (for the audited side `c_{j,k}` and, when `r ∈ C`, the receiver-committed
  branch `b_{j,k,!c}` of the surviving side). Honest receiver's `b_{j,k,side}` and `U` are left
  deferred until `coinSend` (audited side when `s ∈ C`), `stage1Delta` (fresh `Δ_{j,k}`), and
  `stage6OpenD` (fresh `d`).
* **Honest-honest (`C = ∅`):** every opened value (`c^S, c^R, a₀, a₁, b, Δ, δ, d, e₀, e₁`) is
  sampled uniformly without learning any honest input bit; at `recvFinish`, `deliverRecvOT` +
  `commitOutOT` report whether `slotOut` matches `z` so the final linear check opens faithfully.
* **Corrupt receiver (`r ∈ C, s ∉ C`):** at `deliverD`, the simulator submits `comOTRecv` for
  corrupt `r`, invokes `deliverRecvOT`, reads `z` on `r`'s port, sets `e_c := z ^^ R_U` using the
  `b`-branch bits already fixed in `simABits`, and samples `e_{!c}` uniformly.
* **Corrupt sender (`s ∈ C, r ∉ C`):** at `recvFinish`, the simulator submits `comOTSend` for
  corrupt `s` and invokes `deliverRecvOT` + `commitOutOT` on `fComOT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ComOTSim`, `SimSenderData`, `SimSenderPhase`, `SimRecvData`,
  `SimRecvPhase`, `ComOTSimState`, `comOTSim`: the straight-line simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.comOTSim_polyBounded`: constant polynomial call budget `6`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial

/-- Type of a dummy-adversary simulator for `comOTProtocol` against `fComOT`. -/
abbrev ComOTSim : Type 1 :=
  ExecAdversary 2 ComOTInput ComOTOutput ComOTBackdoor ComOTBackdoorReply
    (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR)

/-- Network port specification of `fComOT` behind static-corruption routing. -/
abbrev FComOTRoutedSpec :=
  netSpec (RoutedNetQ 2 ComOTInput ComOTBackdoor) (RoutedNetR ComOTOutput ComOTBackdoorReply)

/-- Simulated honest sender data for one committed OT slot `(sender, otId)` (no honest `b0, b1`).
-/
private structure SimSenderData : Type where
  /-- Sender's committed slot holding `m₀`. -/
  slot0 : ℕ
  /-- Sender's committed slot holding `m₁`. -/
  slot1 : ℕ
  /-- Target receiver slot for `z`. -/
  slotOut : ℕ
  /-- Sampled sender Blum coin shares `c^S_{j,k}`. -/
  cSBits : ℕ → Bool := fun _ => false
  /-- Received receiver Blum coin shares `c^R_{j,k}`. -/
  cRBits : ℕ → Bool := fun _ => false
  /-- Opened Stage-1 offsets `Δ_{j,k}`. -/
  deltaBits : ℕ → Bool := fun _ => false
  /-- Opened Stage-2 branch-0 alignment bits `δ_{j,0}`. -/
  align0 : ℕ → Bool := fun _ => false
  /-- Opened Stage-2 branch-1 alignment bits `δ_{j,1}`. -/
  align1 : ℕ → Bool := fun _ => false

/-- Simulated honest sender phase machine. -/
private inductive SimSenderPhase : Type
  | idle
  | rotSend (d : SimSenderData) (idx : ℕ)
  | waitRecvRot (d : SimSenderData) (idx : ℕ)
  | coinCommit (d : SimSenderData) (idx : ℕ)
  | waitCoinR (d : SimSenderData) (idx : ℕ)
  | coinOpen (d : SimSenderData) (idx : ℕ)
  | auditVerify (d : SimSenderData) (idx : ℕ)
  | waitDelta (d : SimSenderData) (idx : ℕ)
  | openAlign (d : SimSenderData) (j : ℕ)
  | verifyZ (d : SimSenderData) (j : ℕ)
  | verifyCirc (d : SimSenderData) (g : ℕ)
  | waitD (d : SimSenderData)
  | waitFinal (d : SimSenderData) (slotC : ℕ) (e0 e1 : Bool)
  | done (slotC slotOut : ℕ)
  | aborted

/-- Simulated honest receiver data for one committed OT slot `(sender, otId)` (no honest `c` or
`U`). -/
private structure SimRecvData : Type where
  /-- Receiver's committed slot holding choice bit `c`. -/
  slotC : ℕ
  /-- Target receiver slot for `z`. -/
  slotOut : ℕ
  /-- Sampled receiver Blum coin shares `c^R_{j,k}`. -/
  cRBits : ℕ → Bool := fun _ => false
  /-- Opened sender Blum coin shares `c^S_{j,k}`. -/
  cSBits : ℕ → Bool := fun _ => false
  /-- Sampled audited choice bits `b_{j,k,c}` (used when `sender ∈ C`). -/
  audBBits : ℕ → Bool := fun _ => false
  /-- Sampled Stage-1 offsets `Δ_{j,k}`. -/
  deltaBits : ℕ → Bool := fun _ => false
  /-- Sampled Stage-6 mask `d = U ⊕ c`. -/
  dBit : Bool := false

/-- Simulated honest receiver phase machine. -/
private inductive SimRecvPhase : Type
  | idle
  | rotChoose (d : SimRecvData) (idx : ℕ)
  | rotRecv (d : SimRecvData) (idx : ℕ)
  | waitCoinS (d : SimRecvData) (idx : ℕ)
  | coinSend (d : SimRecvData) (idx : ℕ)
  | auditStep (d : SimRecvData) (idx : ℕ)
  | stage1Init (d : SimRecvData)
  | stage1Delta (d : SimRecvData) (idx : ℕ)
  | stage2Z (d : SimRecvData) (j : ℕ)
  | stage2Circ (d : SimRecvData) (g : ℕ)
  | stage6OpenD (d : SimRecvData)
  | stage6Finish (d : SimRecvData)
  | done (slot0 slot1 slotOut : ℕ)
  | aborted

/-- Internal state of `comOTSim cap otCap`. -/
private structure ComOTSimState : Type where
  /-- Internally simulated `fHComAnd (comOTExtCap cap otCap)` state. -/
  simHCom : HComAndState
  /-- Internally simulated dynamic `fot Bool` tables (`0`: forward `0→1`, `1`: reverse `1→0`). -/
  simFOT : Fin 2 → ComOTSid → Option (OTState Bool) := fun _ _ => none
  /-- Lazily sampled honest-sender candidate ROT bits `a_{j,k,side,which}`. -/
  simABits : Fin 2 → ℕ → ℕ → Bool → Option Bool := fun _ _ _ _ => none
  /-- Synced honest sender submissions `(slot0, slot1, slotOut)`. -/
  simSenderAnn : Fin 2 → ℕ → Option ComOTSenderSub := fun _ _ => none
  /-- Synced honest receiver submissions `(slotC, slotOut)`. -/
  simRecvAnn : Fin 2 → ℕ → Option ComOTRecvSub := fun _ _ => none
  /-- Honest receiver's published Blum coin shares `c^R_{j,k}`. -/
  simSentCoinR : Fin 2 → ℕ → ℕ → Option Bool := fun _ _ _ => none
  /-- Simulated honest sender phase state. -/
  simSender : Fin 2 → ℕ → SimSenderPhase := fun _ _ => .idle
  /-- Simulated honest receiver phase state. -/
  simRecv : Fin 2 → ℕ → SimRecvPhase := fun _ _ => .idle

/-! ### State update helpers -/

/-- Update bank `p` of `simHCom` to `b`. -/
private def ComOTSimState.setBank (s : ComOTSimState) (p : Fin 2) (b : HComState) :
    ComOTSimState :=
  { s with
    simHCom := { s.simHCom with hcom := { bank := Function.update s.simHCom.hcom.bank p b } } }

/-- Commit `val` to slot `id` of party `p`'s bank in `simHCom`. -/
private def ComOTSimState.commitSlot (s : ComOTSimState) (p : Fin 2) (id : ℕ) (val : Bool) :
    ComOTSimState :=
  let b := s.simHCom.hcom.bank p
  s.setBank p { b with bits := Function.update b.bits id (some val) }

/-- Record linear opening `ids ↦ val` in party `p`'s bank of `simHCom`. -/
private def ComOTSimState.openSlot (s : ComOTSimState) (p : Fin 2) (ids : List ℕ) (val : Bool) :
    ComOTSimState :=
  let b := s.simHCom.hcom.bank p
  s.setBank p { b with opened := Function.update b.opened ids (some val) }

/-- Update simulated dynamic `fot Bool` session `(dir, sid)` to `st`. -/
private def ComOTSimState.setFOT (s : ComOTSimState) (dir : Fin 2) (sid : ComOTSid)
    (st : OTState Bool) : ComOTSimState :=
  { s with
    simFOT := Function.update s.simFOT dir (Function.update (s.simFOT dir) sid (some st)) }

/-- Record lazily sampled honest-sender bit `simABits sender otId rIdx which := some val`. -/
private def ComOTSimState.setABit (s : ComOTSimState) (sender : Fin 2) (otId rIdx : ℕ)
    (which val : Bool) : ComOTSimState :=
  { s with
    simABits := Function.update s.simABits sender
      (Function.update (s.simABits sender) otId
        (Function.update (s.simABits sender otId) rIdx
          (Function.update (s.simABits sender otId rIdx) which (some val)))) }

/-- Update simulated honest-sender phase `simSender sender otId := ph`. -/
private def ComOTSimState.setSender (s : ComOTSimState) (sender : Fin 2) (otId : ℕ)
    (ph : SimSenderPhase) : ComOTSimState :=
  { s with
    simSender := Function.update s.simSender sender (Function.update (s.simSender sender) otId ph) }

/-- Update simulated honest-receiver phase `simRecv sender otId := ph`. -/
private def ComOTSimState.setRecv (s : ComOTSimState) (sender : Fin 2) (otId : ℕ)
    (ph : SimRecvPhase) : ComOTSimState :=
  { s with
    simRecv := Function.update s.simRecv sender (Function.update (s.simRecv sender) otId ph) }

/-- Record honest receiver's published Blum coin share `c^R` at `(sender, otId, idx)`. -/
private def ComOTSimState.setCoinR (s : ComOTSimState) (sender : Fin 2) (otId idx : ℕ)
    (b : Bool) : ComOTSimState :=
  { s with
    simSentCoinR := Function.update s.simSentCoinR sender
      (Function.update (s.simSentCoinR sender) otId
        (Function.update (s.simSentCoinR sender otId) idx (some b))) }

/-- Update branch `β` of `OTMessages Bool` to `v`. -/
private def OTMessages.setBranch (msgs : OTMessages Bool) (β v : Bool) : OTMessages Bool :=
  if β then { msgs with m₁ := v } else { msgs with m₀ := v }

/-- Pure directional step of `fot Bool` (`dir = 0`: sender `0`, receiver `1`; `dir = 1`: sender `1`,
receiver `0`). -/
private def dirFotStepInput (dir i : Fin 2) (x : OTInput Bool) (st : OTState Bool) :
    Option (OTOutput Bool) × OTState Bool :=
  if i = dir then
    match x with
    | .send msgs =>
      if st.senderMsgs.isNone then (none, { st with senderMsgs := some msgs }) else (none, st)
    | _ => (none, st)
  else
    match x with
    | .choose b =>
      if st.receiverChoice.isNone then (none, { st with receiverChoice := some b }) else (none, st)
    | .query => (st.receiverOutput, st)
    | _ => (none, st)

/-- Pure backdoor step of `fot Bool`. -/
private def fotStepBackdoor (q : OTBackdoor) (st : OTState Bool) :
    OTBackdoorReply × OTState Bool :=
  match q with
  | .query => (.status st.status, st)
  | .deliver =>
    if st.senderMsgs.isSome && st.receiverChoice.isSome && !st.aborted then
      (.ack, { st with delivered := true })
    else (.ack, st)
  | .abort =>
    if !st.delivered then (.ack, { st with aborted := true }) else (.ack, st)

/-! ### Lazy sampling and `fComOT` syncing helpers -/

/-- Sample `simABits sender otId rIdx which` if `none`, else return the existing bit. -/
private def ensureABit (sender : Fin 2) (otId rIdx : ℕ) (which : Bool) (s : ComOTSimState) :
    ProbOracleComp FComOTRoutedSpec (Bool × ComOTSimState) :=
  match s.simABits sender otId rIdx which with
  | some v => pure (v, s)
  | none => do
    let v ← ProbOracleComp.sample unifBool
    return (v, s.setABit sender otId rIdx which v)

/-- Compute the receiver-committed `b`-branch block XOR `A_{j, u}` from `simABits` and corrupt
receiver's committed `b` bits. -/
private def simBlockABranch (c κ : ℕ) (sender : Fin 2) (otId j : ℕ)
    (d : SimSenderData) (s : ComOTSimState) : Bool :=
  let rBank := s.simHCom.hcom.bank (1 - sender)
  xorRange (fun k =>
    let surv := survSide κ d.cSBits d.cRBits j k
    let bVal := (rBank.bits (bSlot c κ otId j k surv)).getD false
    let rIdx := rotIdx κ j k surv
    (s.simABits sender otId rIdx bVal).getD false) (privRep κ)

/-- Sync honest party `p`'s user commitment `id < c` from `fComOT`. -/
private def simSyncCommit (C : Finset (Fin 2)) (c : ℕ) (p : Fin 2) (id : ℕ) (s : ComOTSimState) :
    ProbOracleComp FComOTRoutedSpec ComOTSimState :=
  if p ∈ C || !(id < c) || ((s.simHCom.hcom.bank p).bits id).isSome then pure s
  else do
    let r ← queryNet (.inr (.hcomAnd (.hcom ⟨p, .queryCommit id⟩)))
    return match r with
      | .inr (.hcomAnd (some (.committed _))) => s.commitSlot p id false
      | _ => s

/-- Sync honest party `p`'s user opening `ids` (`ids.all (· < c)`) from `fComOT`. -/
private def simSyncOpen (C : Finset (Fin 2)) (c : ℕ) (p : Fin 2) (ids : List ℕ)
    (s : ComOTSimState) : ProbOracleComp FComOTRoutedSpec ComOTSimState :=
  if p ∈ C || !ids.all (· < c) || ((s.simHCom.hcom.bank p).opened ids).isSome then pure s
  else do
    let r ← queryNet (.inr (.hcomAnd (.hcom ⟨p, .queryOpen ids⟩)))
    return match r with
      | .inr (.hcomAnd (some (.openedLin _ v))) => s.openSlot p ids v
      | _ => s

/-- Sync honest party `p`'s user AND slot `idD < c` from `fComOT`. -/
private def simSyncAnd (C : Finset (Fin 2)) (c : ℕ) (p : Fin 2) (idD : ℕ) (s : ComOTSimState) :
    ProbOracleComp FComOTRoutedSpec ComOTSimState :=
  if p ∈ C || !(idD < c) || s.simHCom.andSlots p idD ≠ .idle then pure s
  else do
    let r ← queryNet (.inr (.hcomAnd (.queryAnd p idD)))
    return match r with
      | .inr (.hcomAnd (some (.andVerified _ idA idB _))) =>
        { s with simHCom := s.simHCom.setAnd p idD (.pending idA idB) }
      | _ => s

/-- Sync honest sender/receiver OT submission announcements from `fComOT.backdoor (.queryOT ..)`. -/
private def simSyncOT (C : Finset (Fin 2)) (oc : ℕ) (sender : Fin 2) (otId : ℕ)
    (s : ComOTSimState) : ProbOracleComp FComOTRoutedSpec ComOTSimState :=
  let needS := sender ∉ C && (s.simSenderAnn sender otId).isNone
  let needR := (1 - sender) ∉ C && (s.simRecvAnn sender otId).isNone
  if !(otId < oc) || (!needS && !needR) then pure s
  else do
    match ← queryNet (.inr (.queryOT sender otId)) with
    | .inr (.otStatus st) =>
      let s1 := if needS then
          match st.senderSub with
          | some sub =>
            let s' := { s with
              simSenderAnn := Function.update s.simSenderAnn sender
                (Function.update (s.simSenderAnn sender) otId (some sub)) }
            let d : SimSenderData :=
              { slot0 := sub.slot0, slot1 := sub.slot1, slotOut := sub.slotOut }
            match s'.simSender sender otId with
            | .idle => s'.setSender sender otId (.rotSend d 0)
            | _ => s'
          | none => s
        else s
      let s2 := if needR then
          match st.recvSub with
          | some sub =>
            let s' := { s1 with
              simRecvAnn := Function.update s1.simRecvAnn sender
                (Function.update (s1.simRecvAnn sender) otId (some sub)) }
            let d : SimRecvData := { slotC := sub.slotC, slotOut := sub.slotOut }
            match s'.simRecv sender otId with
            | .idle => s'.setRecv sender otId (.rotChoose d 0)
            | _ => s'
          | none => s1
        else s1
      return s2
    | _ => return s

/-! ### Simulator outer-network step handlers -/

/-- Simulated `senderStep` for honest `sender ∉ C`. -/
private def simHandleSenderStep (C : Finset (Fin 2)) (c oc κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (s0 : ComOTSimState) : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
  let s ← simSyncOT C oc sender otId s0
  let r := 1 - sender
  let rBank := s.simHCom.hcom.bank r
  match s.simSender sender otId with
  | .rotSend d idx =>
    let ⟨j, k, side⟩ := decodeRot κ idx
    let sid : ComOTSid := ⟨otId, j, k, side⟩
    let s1 := (s.commitSlot sender (a0Slot c κ otId j k side) false).commitSlot
      sender (a1Slot c κ otId j k side) false
    let st0 := (s1.simFOT sender sid).getD {}
    let st1 := if st0.senderMsgs.isNone then { st0 with senderMsgs := some ⟨false, false⟩ } else st0
    let s2 := s1.setFOT sender sid st1
    let next := if idx + 1 < numRots κ then .rotSend d (idx + 1) else .waitRecvRot d 0
    return (.ack, s2.setSender sender otId next)
  | .waitRecvRot d idx =>
    let ⟨j, k, side⟩ := decodeRot κ idx
    let sb := bSlot c κ otId j k side
    let sy := ySlot c κ otId j k side
    if (!rBank.comDelivered sb && rBank.aborted) ||
        (!rBank.comDelivered sy && rBank.aborted) then do
      let _ ← queryNet (.inr (.abortOT sender otId sender))
      return (.ack, s.setSender sender otId .aborted)
    else if rBank.comDelivered sb && rBank.comDelivered sy then
      let next := if idx + 1 < numRots κ then .waitRecvRot d (idx + 1) else .coinCommit d 0
      return (.ack, s.setSender sender otId next)
    else return (.ack, s)
  | .coinCommit d idx =>
    let (j, k) := decodePair κ idx
    let s1 := s.commitSlot sender (cSSlot c κ otId j k) false
    let next := if idx + 1 < numPairs κ then .coinCommit d (idx + 1) else .waitCoinR d 0
    return (.ack, s1.setSender sender otId next)
  | .coinOpen d idx =>
    let (j, k) := decodePair κ idx
    let cS ← ProbOracleComp.sample unifBool
    let cBit := cS ^^ d.cRBits idx
    let audIdx := rotIdx κ j k cBit
    let (a0, s1) ← ensureABit sender otId audIdx false s
    let (a1, s2) ← ensureABit sender otId audIdx true s1
    let s3 ← if r ∈ C then
        (do
          let survIdx := rotIdx κ j k (!cBit)
          let bSurv := (rBank.bits (bSlot c κ otId j k (!cBit))).getD false
          let (_, s') ← ensureABit sender otId survIdx bSurv s2
          pure s')
      else pure s2
    let s4 := ((s3.openSlot sender [cSSlot c κ otId j k] cS).openSlot
      sender [a0Slot c κ otId j k cBit] a0).openSlot sender [a1Slot c κ otId j k cBit] a1
    let d' : SimSenderData := { d with cSBits := Function.update d.cSBits idx cS }
    let next := if idx + 1 < numPairs κ then .coinOpen d' (idx + 1) else .auditVerify d' 0
    return (.ack, s4.setSender sender otId next)
  | .auditVerify d idx =>
    let (j, k) := decodePair κ idx
    let cBit := d.cSBits idx ^^ d.cRBits idx
    let rIdx := rotIdx κ j k cBit
    let lb := [bSlot c κ otId j k cBit]
    let ly := [ySlot c κ otId j k cBit]
    if (!rBank.openDelivered lb && rBank.aborted) ||
        (!rBank.openDelivered ly && rBank.aborted) then do
      let _ ← queryNet (.inr (.abortOT sender otId sender))
      return (.ack, s.setSender sender otId .aborted)
    else if rBank.openDelivered lb && rBank.openDelivered ly then
      match rBank.opened lb, rBank.opened ly with
      | some bVal, some yVal =>
        let expected := (s.simABits sender otId rIdx bVal).getD false
        if yVal == expected then
          let next := if idx + 1 < numPairs κ then .auditVerify d (idx + 1) else .waitDelta d 0
          return (.ack, s.setSender sender otId next)
        else do
          let _ ← queryNet (.inr (.abortOT sender otId sender))
          return (.ack, s.setSender sender otId .aborted)
      | _, _ => return (.ack, s)
    else return (.ack, s)
  | .waitDelta d idx =>
    let (j, k) := decodePair κ idx
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let ld := [bSlot c κ otId j k sSide, uSlot c κ otId]
    if !rBank.openDelivered ld && rBank.aborted then do
      let _ ← queryNet (.inr (.abortOT sender otId sender))
      return (.ack, s.setSender sender otId .aborted)
    else if rBank.openDelivered ld then
      match rBank.opened ld with
      | some deltaVal =>
        let d' : SimSenderData := { d with deltaBits := Function.update d.deltaBits idx deltaVal }
        let next :=
          if idx + 1 < numPairs κ then .waitDelta d' (idx + 1)
          else if 1 < majWidth κ then .openAlign d' 1
          else .verifyZ d' 0
        return (.ack, s.setSender sender otId next)
      | none => return (.ack, s)
    else return (.ack, s)
  | .openAlign d j =>
    let surv := survSide κ d.cSBits d.cRBits
    let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
    let (d0, d1) ← if r ∈ C then
        (do
          let u := (rBank.bits (uSlot c κ otId)).getD false
          let du := simBlockABranch c κ sender otId j d s ^^ simBlockABranch c κ sender otId 0 d s
          let dnu ← ProbOracleComp.sample unifBool
          pure (if u then (dnu, du) else (du, dnu)))
      else
        (do
          let x0 ← ProbOracleComp.sample unifBool
          let x1 ← ProbOracleComp.sample unifBool
          pure (x0, x1))
    let s1 := (s.openSlot sender (alignList c κ otId surv delta false j) d0).openSlot
      sender (alignList c κ otId surv delta true j) d1
    let d' : SimSenderData :=
      { d with align0 := Function.update d.align0 j d0, align1 := Function.update d.align1 j d1 }
    let next := if j + 1 < majWidth κ then .openAlign d' (j + 1) else .verifyZ d' 0
    return (.ack, s1.setSender sender otId next)
  | .verifyZ d j =>
    let surv := survSide κ d.cSBits d.cRBits j
    let d0 := d.align0 j
    let d1 := d.align1 j
    let sz := zSlot c κ otId j
    let lz := zCheckList c κ otId surv j d0 d1
    if (!rBank.comDelivered sz && rBank.aborted) ||
        (!rBank.openDelivered lz && rBank.aborted) then do
      let _ ← queryNet (.inr (.abortOT sender otId sender))
      return (.ack, s.setSender sender otId .aborted)
    else if rBank.comDelivered sz && rBank.openDelivered lz then
      match rBank.opened lz with
      | some v =>
        if v == d0 then
          let next := if j + 1 < majWidth κ then .verifyZ d (j + 1) else .verifyCirc d 0
          return (.ack, s.setSender sender otId next)
        else do
          let _ ← queryNet (.inr (.abortOT sender otId sender))
          return (.ack, s.setSender sender otId .aborted)
      | none => return (.ack, s)
    else return (.ack, s)
  | .verifyCirc d g =>
    let circ := majCircuit κ
    match circ.gates[g]? with
    | none => return (.ack, s.setSender sender otId (.waitD d))
    | some gate =>
      let dstSlot := majWireSlot c κ otId gate.dst
      if !rBank.comDelivered dstSlot && rBank.aborted then do
        let _ ← queryNet (.inr (.abortOT sender otId sender))
        return (.ack, s.setSender sender otId .aborted)
      else match gate with
        | .xor dst srcs const =>
          let lx := circXorList c κ otId dst srcs
          if !rBank.openDelivered lx && rBank.aborted then do
            let _ ← queryNet (.inr (.abortOT sender otId sender))
            return (.ack, s.setSender sender otId .aborted)
          else if rBank.comDelivered dstSlot && rBank.openDelivered lx then
            match rBank.opened lx with
            | some v =>
              if v == const then
                let next := if g + 1 < circ.gates.length then .verifyCirc d (g + 1) else .waitD d
                return (.ack, s.setSender sender otId next)
              else do
                let _ ← queryNet (.inr (.abortOT sender otId sender))
                return (.ack, s.setSender sender otId .aborted)
            | none => return (.ack, s)
          else return (.ack, s)
        | .and _ a b =>
          let sa := majWireSlot c κ otId a
          let sb := majWireSlot c κ otId b
          match s.simHCom.andSlots r dstSlot with
          | .verified a' b' =>
            if a' = sa && b' = sb then
              if rBank.comDelivered dstSlot then
                let next := if g + 1 < circ.gates.length then .verifyCirc d (g + 1) else .waitD d
                return (.ack, s.setSender sender otId next)
              else return (.ack, s)
            else if rBank.aborted then do
              let _ ← queryNet (.inr (.abortOT sender otId sender))
              return (.ack, s.setSender sender otId .aborted)
            else return (.ack, s)
          | .aborted => do
            let _ ← queryNet (.inr (.abortOT sender otId sender))
            return (.ack, s.setSender sender otId .aborted)
          | .idle | .pending _ _ =>
            if rBank.aborted then do
              let _ ← queryNet (.inr (.abortOT sender otId sender))
              return (.ack, s.setSender sender otId .aborted)
            else return (.ack, s)
  | .waitFinal d slotC e0 e1 =>
    let lf := finalCheckList c κ otId d.slotOut slotC e0 e1
    if (!rBank.comDelivered d.slotOut && rBank.aborted) ||
        (!rBank.openDelivered lf && rBank.aborted) then do
      let _ ← queryNet (.inr (.abortOT sender otId sender))
      return (.ack, s.setSender sender otId .aborted)
    else if rBank.comDelivered d.slotOut && rBank.openDelivered lf then
      match rBank.opened lf with
      | some v =>
        if v == e0 then do
          let _ ← queryNet (.inr (.deliverSendOT sender otId))
          return (.ack, s.setSender sender otId (.done slotC d.slotOut))
        else do
          let _ ← queryNet (.inr (.abortOT sender otId sender))
          return (.ack, s.setSender sender otId .aborted)
      | none => return (.ack, s)
    else return (.ack, s)
  | .idle | .waitCoinR _ _ | .waitD _ | .done _ _ | .aborted => return (.ack, s)

/-- Simulated `deliverCoinR` for honest `sender ∉ C`. -/
private def simHandleDeliverCoinR (C : Finset (Fin 2)) (oc κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (bit : Bool) (s0 : ComOTSimState) :
    ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
  let s ← simSyncOT C oc sender otId s0
  match s.simSender sender otId with
  | .waitCoinR d idx =>
    let authOk := if (1 - sender) ∈ C then true else s.simSentCoinR sender otId idx == some bit
    if authOk then
      let d' : SimSenderData := { d with cRBits := Function.update d.cRBits idx bit }
      let next := if idx + 1 < numPairs κ then .waitCoinR d' (idx + 1) else .coinOpen d' 0
      return (.ack, s.setSender sender otId next)
    else return (.ack, s)
  | _ => return (.ack, s)

/-- Simulated `deliverD` for honest `sender ∉ C`. -/
private def simHandleDeliverD (C : Finset (Fin 2)) (c oc κ : ℕ) (sender : Fin 2)
    (otId slotC : ℕ) (s0 : ComOTSimState) :
    ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
  let s ← simSyncOT C oc sender otId s0
  let r := 1 - sender
  let rBank := s.simHCom.hcom.bank r
  match s.simSender sender otId with
  | .waitD d =>
    let authOk := if r ∈ C then true else s.simRecvAnn sender otId == some ⟨slotC, d.slotOut⟩
    if slotC < c && authOk then
      let ld := dOpenList c κ otId slotC
      if (!rBank.comDelivered slotC && rBank.aborted) ||
          (!rBank.openDelivered ld && rBank.aborted) then do
        let _ ← queryNet (.inr (.abortOT sender otId sender))
        return (.ack, s.setSender sender otId .aborted)
      else if rBank.comDelivered slotC && rBank.openDelivered ld then
        match rBank.opened ld with
        | some dBit =>
          let (e0, e1) ← if r ∈ C then
              (do
                let _ ← queryNet (.inl (r, .comOTRecv otId slotC d.slotOut))
                let _ ← queryNet (.inr (.deliverRecvOT sender otId))
                let out ← queryNet (.inl (r, .queryOT sender otId))
                let z := match out with | .inl (some (.otRecvDone _ _ _ _ _ v)) => v | _ => false
                let cBit := (rBank.bits slotC).getD false
                let rU := simBlockABranch c κ sender otId 0 d s
                let ec := z ^^ rU
                let enc ← ProbOracleComp.sample unifBool
                pure (if cBit then (enc, ec) else (ec, enc)))
            else
              (do
                let x0 ← ProbOracleComp.sample unifBool
                let x1 ← ProbOracleComp.sample unifBool
                pure (x0, x1))
          let surv0 := survSide κ d.cSBits d.cRBits 0
          let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
          let s1 := (s.openSlot sender (eOpenList c κ otId surv0 delta0 dBit d.slot0) e0).openSlot
            sender (eOpenList c κ otId surv0 delta0 (!dBit) d.slot1) e1
          return (.ack, s1.setSender sender otId (.waitFinal d slotC e0 e1))
        | none => return (.ack, s)
      else return (.ack, s)
    else return (.ack, s)
  | _ => return (.ack, s)

/-- Simulated `recvStep` for honest receiver `r = 1 - sender ∉ C`. -/
private def simHandleRecvStep (C : Finset (Fin 2)) (c oc κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (s0 : ComOTSimState) : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
  let s ← simSyncOT C oc sender otId s0
  let r := 1 - sender
  let sBank := s.simHCom.hcom.bank sender
  match s.simRecv sender otId with
  | .rotChoose d idx =>
    let ⟨j, k, side⟩ := decodeRot κ idx
    let sid : ComOTSid := ⟨otId, j, k, side⟩
    let s1 := s.commitSlot r (bSlot c κ otId j k side) false
    let st0 := (s1.simFOT sender sid).getD {}
    let st1 := if st0.receiverChoice.isNone then { st0 with receiverChoice := some false } else st0
    let s2 := s1.setFOT sender sid st1
    let next := if idx + 1 < numRots κ then .rotChoose d (idx + 1) else .rotRecv d 0
    return (.ack, s2.setRecv sender otId next)
  | .rotRecv d idx =>
    let ⟨j, k, side⟩ := decodeRot κ idx
    let sa0 := a0Slot c κ otId j k side
    let sa1 := a1Slot c κ otId j k side
    let sid : ComOTSid := ⟨otId, j, k, side⟩
    let st := (s.simFOT sender sid).getD {}
    if (!sBank.comDelivered sa0 && sBank.aborted) || (!sBank.comDelivered sa1 && sBank.aborted) ||
        st.aborted then do
      let _ ← queryNet (.inr (.abortOT sender otId r))
      return (.ack, s.setRecv sender otId .aborted)
    else if sBank.comDelivered sa0 && sBank.comDelivered sa1 &&
        st.delivered && st.senderMsgs.isSome && st.receiverChoice.isSome then
      let s1 := s.commitSlot r (ySlot c κ otId j k side) false
      let next := if idx + 1 < numRots κ then .rotRecv d (idx + 1) else .waitCoinS d 0
      return (.ack, s1.setRecv sender otId next)
    else return (.ack, s)
  | .waitCoinS d idx =>
    let (j, k) := decodePair κ idx
    let scs := cSSlot c κ otId j k
    if !sBank.comDelivered scs && sBank.aborted then do
      let _ ← queryNet (.inr (.abortOT sender otId r))
      return (.ack, s.setRecv sender otId .aborted)
    else if sBank.comDelivered scs then
      let next := if idx + 1 < numPairs κ then .waitCoinS d (idx + 1) else .coinSend d 0
      return (.ack, s.setRecv sender otId next)
    else return (.ack, s)
  | .coinSend d idx => do
    let cR ← ProbOracleComp.sample unifBool
    let bAud ← if sender ∈ C then ProbOracleComp.sample unifBool else pure false
    let d' : SimRecvData :=
      { d with cRBits := Function.update d.cRBits idx cR,
               audBBits := Function.update d.audBBits idx bAud }
    let next := if idx + 1 < numPairs κ then .coinSend d' (idx + 1) else .auditStep d' 0
    return (.coinR (some cR), (s.setCoinR sender otId idx cR).setRecv sender otId next)
  | .auditStep d idx =>
    let (j, k) := decodePair κ idx
    let lcs := [cSSlot c κ otId j k]
    if !sBank.openDelivered lcs && sBank.aborted then do
      let _ ← queryNet (.inr (.abortOT sender otId r))
      return (.ack, s.setRecv sender otId .aborted)
    else if sBank.openDelivered lcs then
      match sBank.opened lcs with
      | some cSVal =>
        let cBit := cSVal ^^ d.cRBits idx
        let la0 := [a0Slot c κ otId j k cBit]
        let la1 := [a1Slot c κ otId j k cBit]
        if (!sBank.openDelivered la0 && sBank.aborted) ||
            (!sBank.openDelivered la1 && sBank.aborted) then do
          let _ ← queryNet (.inr (.abortOT sender otId r))
          return (.ack, s.setRecv sender otId .aborted)
        else if sBank.openDelivered la0 && sBank.openDelivered la1 then
          match sBank.opened la0, sBank.opened la1 with
          | some a0Val, some a1Val =>
            let (bAud, yAud) ← if sender ∈ C then
                let b := d.audBBits idx
                let st := (s.simFOT sender ⟨otId, j, k, cBit⟩).getD {}
                let y := match st.senderMsgs with | some msgs => msgs.select b | none => false
                pure (b, y)
              else
                (do
                  let b ← ProbOracleComp.sample unifBool
                  pure (b, if b then a1Val else a0Val))
            let s1 := (s.openSlot r [bSlot c κ otId j k cBit] bAud).openSlot
              r [ySlot c κ otId j k cBit] yAud
            if yAud == (if bAud then a1Val else a0Val) then
              let d' : SimRecvData := { d with cSBits := Function.update d.cSBits idx cSVal }
              let next := if idx + 1 < numPairs κ then .auditStep d' (idx + 1) else .stage1Init d'
              return (.ack, s1.setRecv sender otId next)
            else do
              let _ ← queryNet (.inr (.abortOT sender otId r))
              return (.ack, s1.setRecv sender otId .aborted)
          | _, _ => return (.ack, s)
        else return (.ack, s)
      | none => return (.ack, s)
    else return (.ack, s)
  | .stage1Init d =>
    let s1 := s.commitSlot r (uSlot c κ otId) false
    return (.ack, s1.setRecv sender otId (.stage1Delta d 0))
  | .stage1Delta d idx =>
    let (j, k) := decodePair κ idx
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let deltaVal ← ProbOracleComp.sample unifBool
    let s1 := s.openSlot r [bSlot c κ otId j k sSide, uSlot c κ otId] deltaVal
    let d' : SimRecvData := { d with deltaBits := Function.update d.deltaBits idx deltaVal }
    let next := if idx + 1 < numPairs κ then .stage1Delta d' (idx + 1) else .stage2Z d' 0
    return (.ack, s1.setRecv sender otId next)
  | .stage2Z d j =>
    let surv := survSide κ d.cSBits d.cRBits
    let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
    if j = 0 then
      let s1 := (s.commitSlot r (zSlot c κ otId 0) false).openSlot
        r (zCheckList c κ otId (surv 0) 0 false false) false
      let next := if 1 < majWidth κ then .stage2Z d 1 else .stage2Circ d 0
      return (.ack, s1.setRecv sender otId next)
    else
      let l0 := alignList c κ otId surv delta false j
      let l1 := alignList c κ otId surv delta true j
      if (!sBank.openDelivered l0 && sBank.aborted) ||
          (!sBank.openDelivered l1 && sBank.aborted) then do
        let _ ← queryNet (.inr (.abortOT sender otId r))
        return (.ack, s.setRecv sender otId .aborted)
      else if sBank.openDelivered l0 && sBank.openDelivered l1 then
        match sBank.opened l0, sBank.opened l1 with
        | some d0, some d1 =>
          let s1 := (s.commitSlot r (zSlot c κ otId j) false).openSlot
            r (zCheckList c κ otId (surv j) j d0 d1) d0
          let next := if j + 1 < majWidth κ then .stage2Z d (j + 1) else .stage2Circ d 0
          return (.ack, s1.setRecv sender otId next)
        | _, _ => return (.ack, s)
      else return (.ack, s)
  | .stage2Circ d g =>
    let circ := majCircuit κ
    match circ.gates[g]? with
    | none => return (.ack, s.setRecv sender otId (.stage6OpenD d))
    | some gate =>
      let dstSlot := majWireSlot c κ otId gate.dst
      let s1 := s.commitSlot r dstSlot false
      let s2 := match gate with
        | .xor dst srcs const => s1.openSlot r (circXorList c κ otId dst srcs) const
        | .and _ a b =>
          if s1.simHCom.andSlots r dstSlot = AndSlotState.idle then
            { s1 with
              simHCom := s1.simHCom.setAnd r dstSlot
                (.pending (majWireSlot c κ otId a) (majWireSlot c κ otId b)) }
          else s1
      let next := if g + 1 < circ.gates.length then .stage2Circ d (g + 1) else .stage6OpenD d
      return (.ack, s2.setRecv sender otId next)
  | .stage6OpenD d => do
    let dBit ← ProbOracleComp.sample unifBool
    let s1 := s.openSlot r (dOpenList c κ otId d.slotC) dBit
    let d' : SimRecvData := { d with dBit := dBit }
    return (.ack, s1.setRecv sender otId (.stage6Finish d'))
  | .idle | .stage6Finish _ | .done _ _ _ | .aborted => return (.ack, s)

/-- Simulated `recvFinish` for honest receiver `r = 1 - sender ∉ C`. -/
private def simHandleRecvFinish (C : Finset (Fin 2)) (c oc κ : ℕ) (sender : Fin 2)
    (otId slot0 slot1 : ℕ) (s0 : ComOTSimState) :
    ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
  let s ← simSyncOT C oc sender otId s0
  let r := 1 - sender
  let sBank := s.simHCom.hcom.bank sender
  match s.simRecv sender otId with
  | .stage6Finish d =>
    let authOk :=
      if sender ∈ C then true else s.simSenderAnn sender otId == some ⟨slot0, slot1, d.slotOut⟩
    if slot0 < c && slot1 < c && authOk then
      let surv0 := survSide κ d.cSBits d.cRBits 0
      let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
      let le0 := eOpenList c κ otId surv0 delta0 d.dBit slot0
      let le1 := eOpenList c κ otId surv0 delta0 (!d.dBit) slot1
      if (!sBank.comDelivered slot0 && sBank.aborted) ||
          (!sBank.comDelivered slot1 && sBank.aborted) ||
          (!sBank.openDelivered le0 && sBank.aborted) ||
          (!sBank.openDelivered le1 && sBank.aborted) then do
        let _ ← queryNet (.inr (.abortOT sender otId r))
        return (.ack, s.setRecv sender otId .aborted)
      else if sBank.comDelivered slot0 && sBank.comDelivered slot1 &&
          sBank.openDelivered le0 && sBank.openDelivered le1 then
        match sBank.opened le0, sBank.opened le1 with
        | some e0, some e1 =>
          let _ ← if sender ∈ C then
              queryNet (.inl (sender, .comOTSend otId slot0 slot1 d.slotOut))
            else pure (.inl none)
          let _ ← queryNet (.inr (.deliverRecvOT sender otId))
          let rMatch ← queryNet (.inr (.commitOutOT sender otId))
          let ok := match rMatch with | .inr (.outMatch (some b)) => b | _ => true
          let s1 := if ((s.simHCom.hcom.bank r).bits d.slotOut).isNone then
              s.commitSlot r d.slotOut false
            else s
          let s2 := s1.openSlot r (finalCheckList c κ otId d.slotOut d.slotC e0 e1)
            (if ok then e0 else !e0)
          return (.ack, s2.setRecv sender otId (.done slot0 slot1 d.slotOut))
        | _, _ => return (.ack, s)
      else return (.ack, s)
    else return (.ack, s)
  | _ => return (.ack, s)

/-! ### Subroutine network handlers (`fHComAnd` and dynamic `fot Bool`) -/

/-- Simulated slot `0` (`fHComAnd`) routed network handler. -/
private def simHandleHComSub (C : Finset (Fin 2)) (c : ℕ)
    (sq : RoutedNetQ 2 HComAndInput HComAndBackdoor) (s : ComOTSimState) :
    ProbOracleComp FComOTRoutedSpec
      (RoutedNetR HComAndOutput (Option HComAndOutput) × ComOTSimState) :=
  match sq with
  | .inl (i, cmd) =>
    if i ∉ C then pure (.inl none, s)
    else
      let res := s.simHCom.stepInput i cmd
      let s1 : ComOTSimState := { s with simHCom := res.2 }
      match cmd with
      | .commit id b => do
        let _ ← if id < c then queryNet (.inl (i, .commit id b)) else pure (.inl none)
        return (.inl res.1, s1)
      | .openLin ids => do
        let _ ← if ids.all (· < c) then queryNet (.inl (i, .openLin ids)) else pure (.inl none)
        return (.inl res.1, s1)
      | .proveAnd idA idB idD => do
        let _ ← if idA < c && idB < c && idD < c && s.simHCom.andSlots i idD == .idle then
            queryNet (.inl (i, .proveAnd idA idB idD))
          else pure (.inl none)
        return (.inl res.1, s1)
      | .queryCommit _ | .queryOpen _ | .queryAnd _ _ _ => pure (.inl res.1, s1)
  | .inr bq =>
    match bq with
    | .hcom ⟨p, .queryCommit id⟩ => do
      let s1 ← simSyncCommit C c p id s
      let res := s1.simHCom.stepBackdoor bq
      return (.inr res.1, { s1 with simHCom := res.2 })
    | .hcom ⟨p, .queryOpen ids⟩ => do
      let s1 ← simSyncOpen C c p ids s
      let res := s1.simHCom.stepBackdoor bq
      return (.inr res.1, { s1 with simHCom := res.2 })
    | .hcom ⟨p, .deliverCommit id⟩ => do
      let s1 ← simSyncCommit C c p id s
      let res := s1.simHCom.stepBackdoor bq
      let _ ← if id < c then queryNet (.inr (.hcomAnd bq)) else pure (.inr .ack)
      return (.inr res.1, { s1 with simHCom := res.2 })
    | .hcom ⟨p, .deliverOpen ids⟩ => do
      let s1 ← simSyncOpen C c p ids s
      let res := s1.simHCom.stepBackdoor bq
      let _ ← if ids.all (· < c) then queryNet (.inr (.hcomAnd bq)) else pure (.inr .ack)
      return (.inr res.1, { s1 with simHCom := res.2 })
    | .hcom ⟨_, .abort⟩ => do
      let res := s.simHCom.stepBackdoor bq
      let _ ← queryNet (.inr (.hcomAnd bq))
      return (.inr res.1, { s with simHCom := res.2 })
    | .queryAnd p idD => do
      let s1 ← simSyncAnd C c p idD s
      let res := s1.simHCom.stepBackdoor bq
      return (.inr res.1, { s1 with simHCom := res.2 })
    | .deliverAnd p idD => do
      let s1 ← simSyncAnd C c p idD s
      let res := s1.simHCom.stepBackdoor bq
      let _ ← if idD < c then queryNet (.inr (.hcomAnd bq)) else pure (.inr .ack)
      return (.inr res.1, { s1 with simHCom := res.2 })
    | .abortAnd p idD => do
      let s1 ← simSyncAnd C c p idD s
      let wasVerified := match s1.simHCom.andSlots p idD with | .verified _ _ => true | _ => false
      let res := s1.simHCom.stepBackdoor bq
      let _ ← if idD < c && !wasVerified then queryNet (.inr (.hcomAnd bq)) else pure (.inr .ack)
      return (.inr res.1, { s1 with simHCom := res.2 })

/-- Simulated slot `1`/`2` (forward/reverse dynamic `fot Bool`) routed network handler. -/
private def simHandleFotSub (C : Finset (Fin 2)) (oc κ : ℕ) (dir : Fin 2)
    (sq : RoutedNetQ 2 (SubSessionInput ComOTSid (OTInput Bool))
      (DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
    (s : ComOTSimState) :
    ProbOracleComp FComOTRoutedSpec
      (RoutedNetR (OTOutput Bool) (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) ×
        ComOTSimState) :=
  match sq with
  | .inl _ => pure (.inl none, s)
  | .inr (.outer ()) => pure (.inr (.inl ()), s)
  | .inr (.sub sid subq) =>
    let st := (s.simFOT dir sid).getD {}
    match subq with
    | .inl (i, x) =>
      if i ∈ C then
        let res := dirFotStepInput dir i x st
        pure (.inr (.inr (.inl res.1)), s.setFOT dir sid res.2)
      else pure (.inr (.inr (.inl none)), s.setFOT dir sid st)
    | .inr .deliver =>
      if st.senderMsgs.isSome && st.receiverChoice.isSome && !st.aborted then
        if !st.delivered && dir ∉ C && (1 - dir) ∈ C &&
            sid.otId < oc && sid.block < majWidth κ && sid.idx < privRep κ then
          match st.senderMsgs, st.receiverChoice with
          | some msgs, some β => do
            let rIdx := rotIdx κ sid.block sid.idx sid.side
            let (v, s1) ← ensureABit dir sid.otId rIdx β s
            let st' := { st with senderMsgs := some (msgs.setBranch β v), delivered := true }
            return (.inr (.inr (.inr .ack)), s1.setFOT dir sid st')
          | _, _ => pure (.inr (.inr (.inr .ack)), s.setFOT dir sid { st with delivered := true })
        else pure (.inr (.inr (.inr .ack)), s.setFOT dir sid { st with delivered := true })
      else pure (.inr (.inr (.inr .ack)), s.setFOT dir sid st)
    | .inr bq =>
      let res := fotStepBackdoor bq st
      pure (.inr (.inr (.inr res.1)), s.setFOT dir sid res.2)

/-- Unified straight-line simulator for the dummy adversary of `comOTProtocol cap otCap` against
`fComOT cap otCap`, covering all static corruption sets `C : Finset (Fin 2)`. -/
def comOTSim (cap otCap : ℕ → ℕ) : ComOTSim := fun κ C =>
  let c := cap κ
  let oc := otCap κ
  { State := ComOTSimState
    init := pure { simHCom := HComAndState.init (comOTExtCap cap otCap κ) }
    handle q s := match q with
      | .inl _ => pure (.inl none, s)
      | .inr (.outer nq) =>
        (fun p => (.inr (.inl p.1), p.2)) <$>
          match nq with
          | .senderStep sender otId =>
            if sender ∈ C then pure (.ack, s) else simHandleSenderStep C c oc κ sender otId s
          | .deliverCoinR sender otId bit =>
            if sender ∈ C then pure (.ack, s) else simHandleDeliverCoinR C oc κ sender otId bit s
          | .deliverD sender otId slotC =>
            if sender ∈ C then pure (.ack, s) else simHandleDeliverD C c oc κ sender otId slotC s
          | .recvStep sender otId =>
            if (1 - sender) ∈ C then pure (.ack, s) else simHandleRecvStep C c oc κ sender otId s
          | .recvFinish sender otId slot0 slot1 =>
            if (1 - sender) ∈ C then pure (.ack, s)
            else simHandleRecvFinish C c oc κ sender otId slot0 slot1 s
      | .inr (.sub j sq) =>
        match j with
        | ⟨0, _⟩ => (fun p => (.inr (.inr ⟨0, p.1⟩), p.2)) <$> simHandleHComSub C c sq s
        | ⟨1, _⟩ => (fun p => (.inr (.inr ⟨1, p.1⟩), p.2)) <$> simHandleFotSub C oc κ 0 sq s
        | ⟨2, _⟩ => (fun p => (.inr (.inr ⟨2, p.1⟩), p.2)) <$> simHandleFotSub C oc κ 1 sq s }

/-! ### Constant polynomial call-budget bound for `comOTSim` -/

private theorem qb_bind {ι : Type} {spec : OracleSpec ι} {α β : Type} (m n : ℕ) {k : ℕ}
    {p : OracleComp spec α} {f : α → OracleComp spec β}
    (hp : OracleComp.IsQueryBounded p m) (hf : ∀ a, OracleComp.IsQueryBounded (f a) n)
    (h : m + n ≤ k := by omega) :
    OracleComp.IsQueryBounded (p >>= f) k :=
  (hp.bind hf).mono h

private theorem qb_simUnif :
    OracleComp.IsQueryBounded
      (ProbOracleComp.sample unifBool : ProbOracleComp FComOTRoutedSpec Bool) 1 :=
  Machine.isQueryBounded_sample unifBool_isQueryBounded

private theorem qb_simQ (q : RoutedNetQ 2 ComOTInput ComOTBackdoor) :
    OracleComp.IsQueryBounded
      (queryNet (NetR := RoutedNetR ComOTOutput ComOTBackdoorReply) q) 1 :=
  OracleComp.IsCostBounded.query _

private theorem qb_ensureABit (sender : Fin 2) (otId rIdx : ℕ) (which : Bool) (s : ComOTSimState) :
    OracleComp.IsQueryBounded (ensureABit sender otId rIdx which s) 1 := by
  dsimp only [ensureABit]
  cases s.simABits sender otId rIdx which
  · exact qb_simUnif.bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · exact OracleComp.IsCostBounded.pure _ 1

private theorem qb_simSyncOT (C : Finset (Fin 2)) (oc : ℕ) (sender : Fin 2) (otId : ℕ)
    (s : ComOTSimState) : OracleComp.IsQueryBounded (simSyncOT C oc sender otId s) 1 := by
  dsimp only [simSyncOT]
  refine qb_ite _ (OracleComp.IsCostBounded.pure _ 1) ((qb_simQ _).bind_zero_right fun r => ?_)
  rcases r with _ | (_ | _ | _ | _) <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem qb_simHandleSenderStep (C : Finset (Fin 2)) (c oc κ : ℕ) (sender : Fin 2)
    (otId : ℕ) (s0 : ComOTSimState) :
    OracleComp.IsQueryBounded (simHandleSenderStep C c oc κ sender otId s0) 6 := by
  dsimp only [simHandleSenderStep]
  refine qb_bind 1 5 (qb_simSyncOT ..) fun s => ?_
  have q1 : ∀ q {α} (f : _ → α),
      OracleComp.IsQueryBounded
        (queryNet (NetR := RoutedNetR ComOTOutput ComOTBackdoorReply) q >>= fun r => pure (f r))
        5 := fun q _ _ =>
    ((qb_simQ q).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  cases s.simSender sender otId with
  | rotSend _ _ | coinCommit _ _ | idle | waitCoinR _ _ | waitD _ | done _ _ | aborted =>
    exact OracleComp.IsCostBounded.pure _ 5
  | waitRecvRot _ _ =>
    exact qb_ite _ (q1 _ _) (qb_ite _ (OracleComp.IsCostBounded.pure _ 5)
      (OracleComp.IsCostBounded.pure _ 5))
  | waitDelta _ _ =>
    exact qb_ite _ (q1 _ _) (qb_ite _ (by
      cases (s.simHCom.hcom.bank (1 - sender)).opened _ <;>
        exact OracleComp.IsCostBounded.pure _ 5)
      (OracleComp.IsCostBounded.pure _ 5))
  | coinOpen _ _ =>
    refine (qb_simUnif.bind fun _ => (qb_ensureABit ..).bind fun _ =>
      (qb_ensureABit ..).bind fun _ =>
        qb_ite (n := 1) _
          ((((qb_ensureABit ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega))
          (((OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega))).mono (by omega)
  | auditVerify _ _ =>
    exact qb_ite _ (q1 _ _) (qb_ite _ (by
      cases (s.simHCom.hcom.bank (1 - sender)).opened _ <;>
        cases (s.simHCom.hcom.bank (1 - sender)).opened _ <;> dsimp only <;>
        first | exact qb_ite _ (OracleComp.IsCostBounded.pure _ 5) (q1 _ _)
              | exact OracleComp.IsCostBounded.pure _ 5)
      (OracleComp.IsCostBounded.pure _ 5))
  | verifyZ _ _ | waitFinal _ _ _ _ =>
    exact qb_ite _ (q1 _ _) (qb_ite _ (by
      cases (s.simHCom.hcom.bank (1 - sender)).opened _ <;> dsimp only <;>
        first | exact qb_ite _ (OracleComp.IsCostBounded.pure _ 5) (q1 _ _)
              | exact qb_ite _ (q1 _ _) (q1 _ _)
              | exact OracleComp.IsCostBounded.pure _ 5)
      (OracleComp.IsCostBounded.pure _ 5))
  | openAlign _ _ =>
    refine (qb_ite (n := 2) _
      (((qb_simUnif.bind fun _ => OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega))
      (((qb_simUnif.bind fun _ => qb_simUnif.bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega))).mono (by omega)
  | verifyCirc d g =>
    dsimp only
    cases (majCircuit κ).gates[g]? with
    | none => exact OracleComp.IsCostBounded.pure _ 5
    | some gate =>
      dsimp only
      refine qb_ite _ (q1 _ _) ?_
      cases gate with
      | xor _ _ _ =>
        exact qb_ite _ (q1 _ _) (qb_ite _ (by
          cases (s.simHCom.hcom.bank (1 - sender)).opened _ <;> dsimp only
          · exact OracleComp.IsCostBounded.pure _ 5
          · exact qb_ite _ (OracleComp.IsCostBounded.pure _ 5) (q1 _ _))
          (OracleComp.IsCostBounded.pure _ 5))
      | and _ _ _ =>
        cases s.simHCom.andSlots (1 - sender) _ <;> dsimp only <;>
          first
          | exact qb_ite _ (qb_ite _ (OracleComp.IsCostBounded.pure _ 5)
              (OracleComp.IsCostBounded.pure _ 5))
              (qb_ite _ (q1 _ _) (OracleComp.IsCostBounded.pure _ 5))
          | exact q1 _ _
          | exact qb_ite _ (q1 _ _) (OracleComp.IsCostBounded.pure _ 5)

private theorem qb_simHandleRecvStep (C : Finset (Fin 2)) (c oc κ : ℕ) (sender : Fin 2)
    (otId : ℕ) (s0 : ComOTSimState) :
    OracleComp.IsQueryBounded (simHandleRecvStep C c oc κ sender otId s0) 6 := by
  dsimp only [simHandleRecvStep]
  refine qb_bind 1 5 (qb_simSyncOT ..) fun s => ?_
  have q1 : ∀ q {α} (f : _ → α),
      OracleComp.IsQueryBounded
        (queryNet (NetR := RoutedNetR ComOTOutput ComOTBackdoorReply) q >>= fun r => pure (f r))
        5 := fun q _ _ =>
    ((qb_simQ q).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  cases s.simRecv sender otId with
  | rotChoose _ _ | stage1Init _ | idle | stage6Finish _ | done _ _ _ | aborted =>
    exact OracleComp.IsCostBounded.pure _ 5
  | stage2Circ _ g =>
    dsimp only
    cases (majCircuit κ).gates[g]? <;> exact OracleComp.IsCostBounded.pure _ 5
  | rotRecv _ _ | waitCoinS _ _ =>
    exact qb_ite _ (q1 _ _) (qb_ite _ (OracleComp.IsCostBounded.pure _ 5)
      (OracleComp.IsCostBounded.pure _ 5))
  | coinSend _ _ =>
    refine (qb_simUnif.bind fun _ =>
      qb_ite (n := 1) _
        ((qb_simUnif.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega))
        (((OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega))).mono (by omega)
  | auditStep _ _ =>
    refine qb_ite _ (q1 _ _) (qb_ite _ ?_ (OracleComp.IsCostBounded.pure _ 5))
    cases (s.simHCom.hcom.bank sender).opened _ <;> dsimp only
    · exact OracleComp.IsCostBounded.pure _ 5
    · refine qb_ite _ (q1 _ _) (qb_ite _ ?_ (OracleComp.IsCostBounded.pure _ 5))
      cases (s.simHCom.hcom.bank sender).opened _ <;>
        cases (s.simHCom.hcom.bank sender).opened _ <;> dsimp only <;>
        try exact OracleComp.IsCostBounded.pure _ 5
      refine (qb_ite (n := 2) _
        (((OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
          qb_ite (n := 1) _ (OracleComp.IsCostBounded.pure _ 1)
            ((qb_simQ _).bind_pure)).mono (by omega))
        (((qb_simUnif.bind fun _ => OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
          qb_ite (n := 1) _ (OracleComp.IsCostBounded.pure _ 1)
            ((qb_simQ _).bind_pure)).mono (by omega))).mono (by omega)
  | stage1Delta _ _ | stage6OpenD _ =>
    exact (qb_simUnif.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | stage2Z _ _ =>
    refine qb_ite _ (OracleComp.IsCostBounded.pure _ 5)
      (qb_ite _ (q1 _ _) (qb_ite _ ?_ (OracleComp.IsCostBounded.pure _ 5)))
    cases (s.simHCom.hcom.bank sender).opened _ <;>
      cases (s.simHCom.hcom.bank sender).opened _ <;> exact OracleComp.IsCostBounded.pure _ 5

private theorem qb_simHandleHComSub (C : Finset (Fin 2)) (c : ℕ)
    (sq : RoutedNetQ 2 HComAndInput HComAndBackdoor) (s : ComOTSimState) :
    OracleComp.IsQueryBounded (simHandleHComSub C c sq s) 6 := by
  have hQ1 : ∀ (cond : Prop) [Decidable cond] (q : RoutedNetQ 2 ComOTInput ComOTBackdoor) {α}
      (f : _ → α),
      OracleComp.IsQueryBounded
        (if cond then queryNet (NetR := RoutedNetR ComOTOutput ComOTBackdoorReply) q >>=
            fun r => pure (f r)
          else (pure (.inr .ack) : ProbOracleComp FComOTRoutedSpec _) >>= fun r => pure (f r)) 1 :=
    fun _ _ q _ _ =>
      qb_ite _ ((qb_simQ q).bind fun _ => OracleComp.IsCostBounded.pure _ 0)
        ((OracleComp.IsCostBounded.pure _ 1).bind fun _ => OracleComp.IsCostBounded.pure _ 0)
  have hSyncC : ∀ p id, OracleComp.IsQueryBounded (simSyncCommit C c p id s) 1 := fun p id =>
    qb_ite _ (OracleComp.IsCostBounded.pure _ 1)
      ((qb_simQ _).bind_zero_right fun _ => OracleComp.IsCostBounded.pure _ 0)
  have hSyncO : ∀ p ids, OracleComp.IsQueryBounded (simSyncOpen C c p ids s) 1 := fun p ids =>
    qb_ite _ (OracleComp.IsCostBounded.pure _ 1)
      ((qb_simQ _).bind_zero_right fun _ => OracleComp.IsCostBounded.pure _ 0)
  have hSyncA : ∀ p idD, OracleComp.IsQueryBounded (simSyncAnd C c p idD s) 1 := fun p idD =>
    qb_ite _ (OracleComp.IsCostBounded.pure _ 1)
      ((qb_simQ _).bind_zero_right fun _ => OracleComp.IsCostBounded.pure _ 0)
  dsimp only [simHandleHComSub]
  rcases sq with ⟨i, cmd⟩ | bq
  · refine qb_ite _ (OracleComp.IsCostBounded.pure _ 6) ?_
    cases cmd with
    | commit _ _ | openLin _ | proveAnd _ _ _ =>
      exact (qb_ite _ ((qb_simQ _).bind fun _ => OracleComp.IsCostBounded.pure _ 0)
        ((OracleComp.IsCostBounded.pure _ 1).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0)).mono (by omega)
    | queryCommit _ | queryOpen _ | queryAnd _ _ _ => exact OracleComp.IsCostBounded.pure _ 6
  · rcases bq with ⟨p, hq⟩ | ⟨p, idD⟩ | ⟨p, idD⟩ | ⟨p, idD⟩
    · cases hq with
      | queryCommit id =>
        exact ((hSyncC p id).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | queryOpen ids =>
        exact ((hSyncO p ids).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | deliverCommit id =>
        exact ((hSyncC p id).bind fun _ => hQ1 ..).mono (by omega)
      | deliverOpen ids =>
        exact ((hSyncO p ids).bind fun _ => hQ1 ..).mono (by omega)
      | abort =>
        exact ((qb_simQ _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact ((hSyncA p idD).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact ((hSyncA p idD).bind fun _ => hQ1 ..).mono (by omega)
    · exact ((hSyncA p idD).bind fun _ => hQ1 ..).mono (by omega)

private theorem qb_simHandleFotSub (C : Finset (Fin 2)) (oc κ : ℕ) (dir : Fin 2)
    (sq : RoutedNetQ 2 (SubSessionInput ComOTSid (OTInput Bool))
      (DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
    (s : ComOTSimState) : OracleComp.IsQueryBounded (simHandleFotSub C oc κ dir sq s) 6 := by
  dsimp only [simHandleFotSub]
  rcases sq with _ | ⟨⟩ | ⟨sid, subq⟩ <;> try exact OracleComp.IsCostBounded.pure _ 6
  rcases subq with ⟨i, x⟩ | bq
  · exact qb_ite _ (OracleComp.IsCostBounded.pure _ 6) (OracleComp.IsCostBounded.pure _ 6)
  · cases bq with
    | deliver =>
      refine qb_ite _ (qb_ite _ ?_ (OracleComp.IsCostBounded.pure _ 6))
        (OracleComp.IsCostBounded.pure _ 6)
      cases ((s.simFOT dir sid).getD {}).senderMsgs <;>
        cases ((s.simFOT dir sid).getD {}).receiverChoice <;> dsimp only <;>
        try exact OracleComp.IsCostBounded.pure _ 6
      exact ((qb_ensureABit ..).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | query | abort => exact OracleComp.IsCostBounded.pure _ 6

private theorem qb_simOuter_sync5 (C : Finset (Fin 2)) (oc : ℕ) (sender : Fin 2) (otId : ℕ)
    (s : ComOTSimState) (cond : Prop) [Decidable cond]
    {k : ComOTSimState → ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState)}
    (hk : ∀ s1, OracleComp.IsQueryBounded (k s1) 5) :
    OracleComp.IsQueryBounded
      ((fun p : ComOTNetR × ComOTSimState =>
          ((Sum.inr (Sum.inl p.1) : RoutedNetR ComOTOutput ComOTFullNetR), p.2)) <$>
        (if cond then pure (.ack, s) else simSyncOT C oc sender otId s >>= k)) 6 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
    qb_ite _ (OracleComp.IsCostBounded.pure _ 6) (qb_bind 1 5 (qb_simSyncOT ..) hk)

/-- Every activation of `comOTSim cap otCap` makes at most `6` calls (independent of `κ`). -/
theorem comOTSim_polyBounded (cap otCap : ℕ → ℕ) :
    (comOTSim cap otCap).PolyBounded 6 := fun κ C => by
  have hev : (6 : Polynomial ℕ).eval κ = 6 := by simp
  rw [hev]
  refine ⟨OracleComp.IsCostBounded.pure _ 6, fun q s => ?_⟩
  rcases q with p | nq | ⟨j, sq⟩
  · exact OracleComp.IsCostBounded.pure _ 6
  · cases nq with
    | senderStep sender otId =>
      dsimp only [comOTSim, StateT.run]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
        qb_ite _ (OracleComp.IsCostBounded.pure _ 6)
          (qb_simHandleSenderStep C (cap κ) (otCap κ) κ sender otId s)
    | deliverCoinR sender otId bit =>
      dsimp only [comOTSim, StateT.run]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
        qb_ite _ (OracleComp.IsCostBounded.pure _ 6) ?_
      dsimp only [simHandleDeliverCoinR]
      refine qb_bind 1 0 (qb_simSyncOT ..) fun s1 => ?_
      cases s1.simSender sender otId <;>
        first | exact qb_ite _ (OracleComp.IsCostBounded.pure _ 0)
                  (OracleComp.IsCostBounded.pure _ 0)
              | exact OracleComp.IsCostBounded.pure _ 0
    | deliverD sender otId slotC =>
      refine qb_simOuter_sync5 C (otCap κ) sender otId s (sender ∈ C) fun s1 => ?_
      cases s1.simSender sender otId with
      | waitD d =>
        refine qb_ite (n := 5) _ (qb_ite (n := 5) _
          (((qb_simQ _).bind_pure).mono (by omega))
          (qb_ite (n := 5) _ ?_ (OracleComp.IsCostBounded.pure _ 5)))
          (OracleComp.IsCostBounded.pure _ 5)
        cases (s1.simHCom.hcom.bank (1 - sender)).opened _ <;> dsimp only
        · exact OracleComp.IsCostBounded.pure _ 5
        · exact (qb_ite (n := 4) _
            ((((qb_simQ _).bind fun _ => (qb_simQ _).bind fun _ =>
              (qb_simQ _).bind fun _ => qb_simUnif.bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega))
            ((((qb_simUnif.bind fun _ => qb_simUnif.bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)))).mono (by omega)
      | _ => exact OracleComp.IsCostBounded.pure _ 5
    | recvStep sender otId =>
      dsimp only [comOTSim, StateT.run]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
        qb_ite _ (OracleComp.IsCostBounded.pure _ 6)
          (qb_simHandleRecvStep C (cap κ) (otCap κ) κ sender otId s)
    | recvFinish sender otId slot0 slot1 =>
      refine qb_simOuter_sync5 C (otCap κ) sender otId s ((1 - sender) ∈ C) fun s1 => ?_
      cases s1.simRecv sender otId with
      | stage6Finish d =>
        refine qb_ite (n := 5) _ (qb_ite (n := 5) _
          (((qb_simQ _).bind_pure).mono (by omega))
          (qb_ite (n := 5) _ ?_ (OracleComp.IsCostBounded.pure _ 5)))
          (OracleComp.IsCostBounded.pure _ 5)
        cases (s1.simHCom.hcom.bank sender).opened _ <;>
          cases (s1.simHCom.hcom.bank sender).opened _ <;> dsimp only <;>
          try exact OracleComp.IsCostBounded.pure _ 5
        exact (qb_ite (n := 3) _
          (((qb_simQ _).bind fun _ => (qb_simQ _).bind fun _ => (qb_simQ _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega))
          (((OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
            (qb_simQ _).bind fun _ => (qb_simQ _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega))).mono (by omega)
      | _ => exact OracleComp.IsCostBounded.pure _ 5
  · dsimp only [comOTSim, StateT.run]
    fin_cases j <;> refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    · exact qb_simHandleHComSub C (cap κ) sq s
    · exact qb_simHandleFotSub C (otCap κ) κ 0 sq s
    · exact qb_simHandleFotSub C (otCap κ) κ 1 sq s

end Cslib.Crypto.Protocols.UC
