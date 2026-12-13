/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment

/-!
# Ideal UC Bidirectional Committed 1-out-of-2 Oblivious Transfer (`fComOT`)

This module defines the deterministic zero-call two-party ideal functionality `fComOT cap otCap`
for bidirectional committed 1-out-of-2 oblivious transfer extending `fHComAnd cap`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/HomomorphicCommitment.lean`) in this library's
call-bounded, static-corruption, pull-based UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, adapting [Canetti2020], Section 4).

## Functionality summary

`fComOT cap otCap` maintains an underlying `HComAndState` (two directional XOR-homomorphic
commitment banks on slots `< cap κ` with committed-AND proofs) plus bidirectional committed OT
slots indexed by `(sender : Fin 2, otId : ℕ)` with `otId < otCap κ`:

* **Base operations:** `commit`, `openLin`, `queryCommit`, `queryOpen`, `proveAnd`, and `queryAnd`
  act identically to `fHComAnd cap` on slots `< cap κ`.
* **Committed OT submission:** `sender` submits `comOTSend otId slot0 slot1 slotOut` (write-once,
  requiring `otId < otCap κ`, `slot0, slot1, slotOut < cap κ`, and `slot0, slot1` already committed
  in `bank sender`). Receiver `1 - sender` submits `comOTRecv otId slotC slotOut` (write-once,
  requiring `otId < otCap κ`, `slotC, slotOut < cap κ`, and `slotC` already committed in
  `bank (1 - sender)`).
* **Committed OT delivery and abort:** Once both parties have submitted with matching `slotOut`,
  let `z := if c then b₁ else b₀` where `b₀, b₁` are `sender`'s committed bits at `slot0, slot1`
  and `c` is receiver's committed bit at `slotC`.
  * `deliverRecvOT sender otId` releases `z` to receiver `1 - sender` (`queryOT sender otId`
    returns `some (.otRecvDone sender otId slot0 slot1 slotOut z)`) provided receiver has not
    aborted this OT slot.
  * `commitOutOT sender otId` (after `deliverRecvOT`) writes `z` into `(bank (1 - sender)).bits
    slotOut` if that slot is uncommitted, returning `.outMatch (some true)`, or checks equality
    against an already-committed bit `b'`, returning `.outMatch (some (decide (b' = z)))`.
    Commitment receipt delivery (`comDelivered slotOut`) remains separately scheduled via
    `hcomAnd (.hcom ⟨1 - sender, .deliverCommit slotOut⟩)`.
  * `deliverSendOT sender otId` confirms delivery to `sender` (`queryOT sender otId` returns
    `some (.otSenderDone otId slotC slotOut)`) provided `recvDelivered = true`,
    `(bank (1 - sender)).bits slotOut = some z`, `(bank (1 - sender)).comDelivered slotOut = true`,
    and `sender` has not aborted this OT slot.
  * `abortOT sender otId party` aborts `party`'s view of `(sender, otId)` if `party` has not yet
    received delivery for that OT slot; delivered outputs persist after a later abort.

All port types are `κ`-independent, so `fComOT cap otCap` composes under `UC.compose`,
`UC.composeMulti`, `UC.composeHetFamily`, `UC.composeDyn`, and `IdealFunctionality.embedPair`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ComOTInput`, `ComOTOutput`, `ComOTSlotStatus`, `ComOTBackdoor`,
  `ComOTBackdoorReply`: party and backdoor port types for `fComOT`.
* `Cslib.Crypto.Protocols.UC.ComOTSenderSub`, `ComOTRecvSub`, `ComOTSlotState`, `ComOTState`:
  per-slot and global state records extending `HComAndState`.
* `Cslib.Crypto.Protocols.UC.fComOT`: the bidirectional ideal committed 1-out-of-2 OT functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.fComOT_polyBounded`: zero-call budget bound for `fComOT`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Party and backdoor port types -/

/-- Party inputs to `fComOT`: all `fHComAnd` operations plus committed 1-out-of-2 OT submission
(`comOTSend`, `comOTRecv`) and non-consuming output polling (`queryOT`). -/
inductive ComOTInput : Type
  | commit (id : ℕ) (b : Bool)
  | openLin (ids : List ℕ)
  | queryCommit (id : ℕ)
  | queryOpen (ids : List ℕ)
  | proveAnd (idA idB idD : ℕ)
  | queryAnd (idA idB idD : ℕ)
  | comOTSend (otId slot0 slot1 slotOut : ℕ)
  | comOTRecv (otId slotC slotOut : ℕ)
  | queryOT (sender : Fin 2) (otId : ℕ)
  deriving DecidableEq, Repr

/-- Party outputs of `fComOT`: all `fHComAnd` outputs plus sender/receiver committed-OT completion
tokens. -/
inductive ComOTOutput : Type
  | committed (id : ℕ)
  | openedLin (ids : List ℕ) (val : Bool)
  | andVerified (sender : Fin 2) (idA idB idD : ℕ)
  | otSenderDone (otId slotC slotOut : ℕ)
  | otRecvDone (sender : Fin 2) (otId slot0 slot1 slotOut : ℕ) (val : Bool)
  | aborted
  deriving DecidableEq, Repr

/-- Embed an `HComAndOutput` into `ComOTOutput`. -/
@[expose] def HComAndOutput.toComOT : HComAndOutput → ComOTOutput
  | .committed id => .committed id
  | .openedLin ids v => .openedLin ids v
  | .andVerified s idA idB idD => .andVerified s idA idB idD
  | .aborted => .aborted

/-- Sender's recorded slot triple `(slot0, slot1, slotOut)` for one committed OT slot. -/
structure ComOTSenderSub : Type where
  /-- Committed sender slot holding message bit `m₀`. -/
  slot0 : ℕ
  /-- Committed sender slot holding message bit `m₁`. -/
  slot1 : ℕ
  /-- Target receiver slot for the selected bit. -/
  slotOut : ℕ
  deriving DecidableEq, Repr

/-- Receiver's recorded slot pair `(slotC, slotOut)` for one committed OT slot. -/
structure ComOTRecvSub : Type where
  /-- Committed receiver slot holding choice bit `c`. -/
  slotC : ℕ
  /-- Target receiver slot for the selected bit. -/
  slotOut : ℕ
  deriving DecidableEq, Repr

/-- Non-leaking backdoor metadata for one committed OT slot `(sender, otId)` (exposes only public
slot indices and lifecycle flags, never committed bit values). -/
structure ComOTSlotStatus : Type where
  /-- Sender's submitted `(slot0, slot1, slotOut)`, if any. -/
  senderSub : Option ComOTSenderSub
  /-- Receiver's submitted `(slotC, slotOut)`, if any. -/
  recvSub : Option ComOTRecvSub
  /-- Whether receiver's output bit has been released. -/
  recvDelivered : Bool
  /-- Whether sender's completion confirmation has been released. -/
  senderDelivered : Bool
  /-- Whether receiver's view of this OT slot has been aborted. -/
  recvAborted : Bool
  /-- Whether sender's view of this OT slot has been aborted. -/
  senderAborted : Bool
  deriving DecidableEq, Repr

/-- Backdoor queries of `fComOT`: forwarded `fHComAnd` commands plus committed-OT status query,
receiver delivery, output-slot commitment/consistency check, sender confirmation, and per-party
abort. -/
inductive ComOTBackdoor : Type
  | hcomAnd (q : HComAndBackdoor)
  | queryOT (sender : Fin 2) (otId : ℕ)
  | deliverRecvOT (sender : Fin 2) (otId : ℕ)
  | commitOutOT (sender : Fin 2) (otId : ℕ)
  | deliverSendOT (sender : Fin 2) (otId : ℕ)
  | abortOT (sender : Fin 2) (otId : ℕ) (party : Fin 2)
  deriving DecidableEq, Repr

/-- Backdoor replies of `fComOT`. -/
inductive ComOTBackdoorReply : Type
  | hcomAnd (r : Option HComAndOutput)
  | otStatus (st : ComOTSlotStatus)
  | outMatch (ok : Option Bool)
  | ack
  deriving DecidableEq, Repr

/-! ### Internal state and pure step transitions -/

/-- Internal lifecycle state of one committed OT slot `(sender, otId)`. -/
structure ComOTSlotState : Type where
  /-- Sender's write-once submission `(slot0, slot1, slotOut)`. -/
  senderSub : Option ComOTSenderSub := none
  /-- Receiver's write-once submission `(slotC, slotOut)`. -/
  recvSub : Option ComOTRecvSub := none
  /-- Computed selected output bit `z = if c then b₁ else b₀`, latched on `deliverRecvOT`. -/
  outputBit : Option Bool := none
  /-- Whether receiver `1 - sender` has received `.otRecvDone`. -/
  recvDelivered : Bool := false
  /-- Whether sender `sender` has received `.otSenderDone`. -/
  senderDelivered : Bool := false
  /-- Whether receiver `1 - sender` has observed `.aborted` for this OT slot. -/
  recvAborted : Bool := false
  /-- Whether sender `sender` has observed `.aborted` for this OT slot. -/
  senderAborted : Bool := false
  deriving DecidableEq, Repr

/-- Extract public non-leaking metadata from `ComOTSlotState`. -/
@[expose] def ComOTSlotState.status (st : ComOTSlotState) : ComOTSlotStatus where
  senderSub := st.senderSub
  recvSub := st.recvSub
  recvDelivered := st.recvDelivered
  senderDelivered := st.senderDelivered
  recvAborted := st.recvAborted
  senderAborted := st.senderAborted

/-- Internal state of `fComOT cap otCap`. -/
structure ComOTState : Type where
  /-- Underlying bidirectional XOR-homomorphic commitment and committed-AND state (`cap κ`). -/
  hcomAnd : HComAndState
  /-- Dynamic committed-OT slot capacity `otCap κ` fixed at initialization. -/
  otCap : ℕ
  /-- Per-sender, per-`otId` committed OT slot states. -/
  otSlots : Fin 2 → ℕ → ComOTSlotState := fun _ _ => {}

/-- Initial `ComOTState` with commitment slot capacity `c` and committed-OT capacity `oc`. -/
@[expose] def ComOTState.init (c oc : ℕ) : ComOTState where
  hcomAnd := HComAndState.init c
  otCap := oc

/-- Update `otSlots sender otId` to `st` in `ComOTState`. -/
@[expose] def ComOTState.setOT (s : ComOTState) (sender : Fin 2) (otId : ℕ)
    (st : ComOTSlotState) : ComOTState :=
  { s with
    otSlots := Function.update s.otSlots sender (Function.update (s.otSlots sender) otId st) }

/-- Compute `(slotOut, z)` when both parties have submitted matching `slotOut` on `(sender, otId)`
and `slot0`, `slot1`, `slotC` are committed in their respective banks. -/
@[expose] def ComOTState.evalOT? (s : ComOTState) (sender : Fin 2) (otId : ℕ) :
    Option (ℕ × Bool) :=
  let st := s.otSlots sender otId
  match st.senderSub, st.recvSub with
  | some sSub, some rSub =>
    if sSub.slotOut = rSub.slotOut then
      let recv := 1 - sender
      match (s.hcomAnd.hcom.bank sender).bits sSub.slot0,
          (s.hcomAnd.hcom.bank sender).bits sSub.slot1,
          (s.hcomAnd.hcom.bank recv).bits rSub.slotC with
      | some b0, some b1, some c => some (rSub.slotOut, if c then b1 else b0)
      | _, _, _ => none
    else none
  | _, _ => none

/-- Forward a base `HComAndInput` to `s.hcomAnd`. -/
@[expose] def ComOTState.stepHComAnd (i : Fin 2) (x : HComAndInput) (s : ComOTState) :
    Option ComOTOutput × ComOTState :=
  let res := s.hcomAnd.stepInput i x
  (res.1.map HComAndOutput.toComOT, { s with hcomAnd := res.2 })

/-- Pure party-port transition of `fComOT`. -/
@[expose] def ComOTState.stepInput (i : Fin 2) (x : ComOTInput) (s : ComOTState) :
    Option ComOTOutput × ComOTState :=
  match x with
  | .commit id b => s.stepHComAnd i (.commit id b)
  | .openLin ids => s.stepHComAnd i (.openLin ids)
  | .queryCommit id => s.stepHComAnd i (.queryCommit id)
  | .queryOpen ids => s.stepHComAnd i (.queryOpen ids)
  | .proveAnd idA idB idD => s.stepHComAnd i (.proveAnd idA idB idD)
  | .queryAnd idA idB idD =>
    let sender := 1 - i
    let cap := (s.hcomAnd.hcom.bank sender).cap
    if idA < cap && idB < cap && idD < cap then s.stepHComAnd i (.queryAnd idA idB idD)
    else (if (s.hcomAnd.hcom.bank sender).aborted then some .aborted else none, s)
  | .comOTSend otId slot0 slot1 slotOut =>
    let bank := s.hcomAnd.hcom.bank i
    let st := s.otSlots i otId
    if otId < s.otCap && slot0 < bank.cap && slot1 < bank.cap && slotOut < bank.cap &&
        st.senderSub.isNone && (bank.bits slot0).isSome && (bank.bits slot1).isSome then
      (none, s.setOT i otId { st with senderSub := some ⟨slot0, slot1, slotOut⟩ })
    else (none, s)
  | .comOTRecv otId slotC slotOut =>
    let sender := 1 - i
    let bank := s.hcomAnd.hcom.bank i
    let st := s.otSlots sender otId
    if otId < s.otCap && slotC < bank.cap && slotOut < bank.cap &&
        st.recvSub.isNone && (bank.bits slotC).isSome then
      (none, s.setOT sender otId { st with recvSub := some ⟨slotC, slotOut⟩ })
    else (none, s)
  | .queryOT sender otId =>
    let st := s.otSlots sender otId
    if i = sender then
      if st.senderDelivered then
        match st.senderSub, st.recvSub with
        | some sSub, some rSub => (some (.otSenderDone otId rSub.slotC sSub.slotOut), s)
        | _, _ => (none, s)
      else if st.senderAborted then (some .aborted, s)
      else (none, s)
    else
      if st.recvDelivered then
        match st.senderSub, st.recvSub, st.outputBit with
        | some sSub, some rSub, some z =>
          (some (.otRecvDone sender otId sSub.slot0 sSub.slot1 rSub.slotOut z), s)
        | _, _, _ => (none, s)
      else if st.recvAborted then (some .aborted, s)
      else (none, s)

/-- Pure backdoor transition of `fComOT`. -/
@[expose] def ComOTState.stepBackdoor (q : ComOTBackdoor) (s : ComOTState) :
    ComOTBackdoorReply × ComOTState :=
  match q with
  | .hcomAnd bq =>
    match bq with
    | .abortAnd sender idD =>
      if idD < (s.hcomAnd.hcom.bank sender).cap then
        let res := s.hcomAnd.stepBackdoor bq
        (.hcomAnd res.1, { s with hcomAnd := res.2 })
      else (.hcomAnd none, s)
    | _ =>
      let res := s.hcomAnd.stepBackdoor bq
      (.hcomAnd res.1, { s with hcomAnd := res.2 })
  | .queryOT sender otId =>
    (.otStatus (s.otSlots sender otId).status, s)
  | .deliverRecvOT sender otId =>
    let st := s.otSlots sender otId
    if otId < s.otCap && !st.recvAborted && !st.recvDelivered then
      match s.evalOT? sender otId with
      | some (_, z) =>
        (.ack, s.setOT sender otId { st with recvDelivered := true, outputBit := some z })
      | none => (.ack, s)
    else (.ack, s)
  | .commitOutOT sender otId =>
    let st := s.otSlots sender otId
    let recv := 1 - sender
    if otId < s.otCap && st.recvDelivered then
      match st.recvSub, st.outputBit with
      | some rSub, some z =>
        let rBank := s.hcomAnd.hcom.bank recv
        if rSub.slotOut < rBank.cap then
          match rBank.bits rSub.slotOut with
          | none =>
            let rBank' := { rBank with bits := Function.update rBank.bits rSub.slotOut (some z) }
            let hcom' : HCom2State := { bank := Function.update s.hcomAnd.hcom.bank recv rBank' }
            (.outMatch (some true), { s with hcomAnd := { s.hcomAnd with hcom := hcom' } })
          | some b' => (.outMatch (some (decide (b' = z))), s)
        else (.outMatch none, s)
      | _, _ => (.outMatch none, s)
    else (.outMatch none, s)
  | .deliverSendOT sender otId =>
    let st := s.otSlots sender otId
    let recv := 1 - sender
    let rBank := s.hcomAnd.hcom.bank recv
    if otId < s.otCap && !st.senderAborted && st.recvDelivered then
      match st.senderSub, st.recvSub, st.outputBit with
      | some sSub, some rSub, some z =>
        if sSub.slotOut = rSub.slotOut && rBank.bits rSub.slotOut = some z &&
            rBank.comDelivered rSub.slotOut then
          (.ack, s.setOT sender otId { st with senderDelivered := true })
        else (.ack, s)
      | _, _, _ => (.ack, s)
    else (.ack, s)
  | .abortOT sender otId party =>
    let st := s.otSlots sender otId
    if party = sender then
      if st.senderDelivered then (.ack, s)
      else (.ack, s.setOT sender otId { st with senderAborted := true })
    else
      if st.recvDelivered then (.ack, s)
      else (.ack, s.setOT sender otId { st with recvAborted := true })

/-! ### Ideal functionality `fComOT` and zero-call budget -/

/-- Ideal bidirectional two-party committed 1-out-of-2 oblivious transfer functionality extending
`fHComAnd cap` with `otCap κ` committed OT slots per direction (`sender : Fin 2`). -/
@[expose] def fComOT (cap otCap : ℕ → ℕ) :
    IdealFunctionality 2 ComOTInput ComOTOutput ComOTBackdoor ComOTBackdoorReply where
  State := ComOTState
  init κ _ := pure (ComOTState.init (cap κ) (otCap κ))
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := pure (s.stepBackdoor q)

/-- `fComOT cap otCap` is purely deterministic and makes zero oracle calls per activation. -/
theorem fComOT_polyBounded (cap otCap : ℕ → ℕ) :
    (fComOT cap otCap).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)

/-! ### Checked boundary witnesses -/

/-- Both choice bits (`c = false` and `c = true`) commit the selected bit into `slotOut`, support
subsequent `openLin` on `slotOut`, and confirm completion to both sender and receiver. -/
private example :
    let s0 := ComOTState.init 6 2
    -- Sender 0 commits m₀ = true at slot 0, m₁ = false at slot 1.
    let s1 := (s0.stepInput 0 (.commit 0 true)).2
    let s2 := (s1.stepInput 0 (.commit 1 false)).2
    -- Receiver 1 commits c₀ = false at slot 0 and c₁ = true at slot 1.
    let s3 := (s2.stepInput 1 (.commit 0 false)).2
    let s4 := (s3.stepInput 1 (.commit 1 true)).2
    -- OT 0 (c = false → z = true into slotOut = 2), OT 1 (c = true → z = false into slotOut = 3).
    let s5 := (s4.stepInput 0 (.comOTSend 0 0 1 2)).2
    let s6 := (s5.stepInput 1 (.comOTRecv 0 0 2)).2
    let s7 := (s6.stepBackdoor (.deliverRecvOT 0 0)).2
    let s8 := (s7.stepBackdoor (.commitOutOT 0 0)).2
    let s9 := (s8.stepBackdoor (.hcomAnd (.hcom ⟨1, .deliverCommit 2⟩))).2
    let s10 := (s9.stepBackdoor (.deliverSendOT 0 0)).2
    let s11 := (s10.stepInput 0 (.comOTSend 1 0 1 3)).2
    let s12 := (s11.stepInput 1 (.comOTRecv 1 1 3)).2
    let s13 := (s12.stepBackdoor (.deliverRecvOT 0 1)).2
    let s14 := (s13.stepBackdoor (.commitOutOT 0 1)).2
    let s15 := (s14.stepBackdoor (.hcomAnd (.hcom ⟨1, .deliverCommit 3⟩))).2
    let s16 := (s15.stepBackdoor (.deliverSendOT 0 1)).2
    -- Receiver opens XOR of both committed OT outputs `[2, 3]` -> `true ^^ false = true`.
    let s17 := (s16.stepInput 1 (.openLin [2, 3])).2
    let s18 := (s17.stepBackdoor (.hcomAnd (.hcom ⟨1, .deliverOpen [2, 3]⟩))).2
    (s18.stepInput 1 (.queryOT 0 0)).1 = some (.otRecvDone 0 0 0 1 2 true) ∧
    (s18.stepInput 0 (.queryOT 0 0)).1 = some (.otSenderDone 0 0 2) ∧
    (s18.stepInput 1 (.queryOT 0 1)).1 = some (.otRecvDone 0 1 0 1 3 false) ∧
    (s18.stepInput 0 (.queryOT 0 1)).1 = some (.otSenderDone 1 1 3) ∧
    (s18.stepInput 0 (.queryOpen [2, 3])).1 = some (.openedLin [2, 3] true) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Wrong pre-committed `slotOut` rejection and abort boundary: pre-committing `false ≠ true` in
`slotOut` causes `commitOutOT` to report `.outMatch (some false)` and `deliverSendOT` to refuse
delivery, while `abortOT` aborts undelivered parties without retracting already-delivered output. -/
private example :
    let s0 := ComOTState.init 4 1
    let s1 := (s0.stepInput 0 (.commit 0 true)).2
    let s2 := (s1.stepInput 0 (.commit 1 false)).2
    let s3 := (s2.stepInput 1 (.commit 0 false)).2
    let s4 := (s3.stepInput 1 (.commit 2 false)).2
    let s5 := (s4.stepInput 0 (.comOTSend 0 0 1 2)).2
    let s6 := (s5.stepInput 1 (.comOTRecv 0 0 2)).2
    let s7 := (s6.stepBackdoor (.deliverRecvOT 0 0)).2
    let r8 := s7.stepBackdoor (.commitOutOT 0 0)
    let s9 := (r8.2.stepBackdoor (.hcomAnd (.hcom ⟨1, .deliverCommit 2⟩))).2
    let s10 := (s9.stepBackdoor (.deliverSendOT 0 0)).2
    let s11 := (s10.stepBackdoor (.abortOT 0 0 0)).2
    let s12 := (s11.stepBackdoor (.abortOT 0 0 1)).2
    r8.1 = .outMatch (some false) ∧
    (s10.stepInput 0 (.queryOT 0 0)).1 = none ∧
    (s11.stepInput 0 (.queryOT 0 0)).1 = some .aborted ∧
    (s12.stepInput 1 (.queryOT 0 0)).1 = some (.otRecvDone 0 0 0 1 2 true) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Cslib.Crypto.Protocols.UC
