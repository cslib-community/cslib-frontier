/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Defs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Handlers
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Signature

/-!
# An authenticated channel from signatures and an embedded registration channel

This module defines a two-party protocol `authChannelProtocol` that carries one message from party
`0 : Fin 2`, the sender, to party `1 : Fin 2`, the receiver, over an unauthenticated wire. The
sender obtains a key from the ideal signature functionality `fsig`, registers it on an embedded
key-registration authenticated channel `fauth D.key`, and has its message signed; the receiver
accepts a pair of a message and a signature from the wire once `fsig` has verified it under the
registered key. The module also defines the simulator `authChannelSim` and the single-step
transition function `authChanStep`; proving UC emulation/realization of `fauth` is left to
follow-up work tracked under #8377.

The protocol and the simulator are constructions of this library for the execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`. They adapt the authentication protocol over
signatures and registered keys of [Canetti2004] to this model and are not a transcription of it.
The conventions are:

* *Two fixed parties, one message, static corruption.* The program of a corrupted party is not
  run. The adversary acts for that party on the routed ports of `fsig` and of the embedded key
  registration.
* *One subroutine.* A hybrid protocol of this library calls one subroutine, here `fsig`. The key
  registration is embedded via `fauth D.key`
  (`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean`): `authChannelProtocol` keeps
  its `AuthState` and answers its network port with `IdealFunctionality.routedStep`. The wire is
  a slot of the protocol state that the adversary reads, and from which it delivers any pair it
  likes.
* *Pull model, steps scheduled by the adversary.* The authenticated channel `fauth` shows the
  adversary only the recorded word, whereas every request to `fsig` is visible on the backdoor of
  `fsig`. An honest party therefore calls `fsig` only in the activation in which the sender records
  its message, or when the adversary schedules a step on the network port (`AuthWireQ.tickSender`,
  `AuthWireQ.deliver`, `AuthWireQ.tickReceiver`). The receiver's input only reads the accepted
  message.
* *Word domains.* Messages, keys and signatures that an honest party stores are words of the
  domains `AuthChanDomains`, and every activation starts from the normal form
  `AuthChanState.clean` of the state.

Multi-message, multi-session and adaptive-corruption channels are tracked in #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthChanDomains`: the word domains.
* `Cslib.Crypto.Protocols.UC.SigScript`: deterministic programs of a party over `fsig`, with the
  two readings `SigScript.program` and `SigScript.run`.
* `Cslib.Crypto.Protocols.UC.AuthChanState`, `Cslib.Crypto.Protocols.UC.authChannelProtocol`: the
  protocol.
* `Cslib.Crypto.Protocols.UC.authChanStep`: a network activation of the protocol over `fsig` as a
  function of the protocol state and the state of `fsig`.
* `Cslib.Crypto.Protocols.UC.authChannelSim`: the simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthChanState.clean_clean`: idempotence of the normal form
  `AuthChanState.clean`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004]
  (Cryptology ePrint Archive, Report 2003/239; August 15, 2004 revision; section locator not
  verified): authentication from signatures and registered keys.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: the framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Domains and network interface -/

/-- The word domains of the authenticated channel at each security parameter: the messages the
channel carries, the public keys the key registration accepts, and the signatures the sender puts
on the wire. -/
structure AuthChanDomains : Type where
  /-- The message domain at each security parameter. -/
  msg : ℕ → List Bool → Bool
  /-- The domain of public keys at each security parameter. -/
  key : ℕ → List Bool → Bool
  /-- The domain of signatures at each security parameter. -/
  sig : ℕ → List Bool → Bool

/-- The queries of the unauthenticated wire of `authChannelProtocol`, which also schedule the
steps of the honest parties: read the pair on the wire (`read`), deliver the pair `(msg, sig)` to
the receiver (`deliver msg sig`), let the sender take its next step (`tickSender`), and let the
receiver ask for the verdict on the delivered pair (`tickReceiver`). -/
inductive AuthWireQ : Type
  | read
  | deliver (msg sig : List Bool)
  | tickSender
  | tickReceiver
  deriving DecidableEq, Repr

/-- The party whose step a wire query schedules: the sender for `tickSender`, the receiver
otherwise (`read` schedules no step). -/
@[expose] def AuthWireQ.party : AuthWireQ → Fin 2
  | .tickSender => 0
  | _ => 1

/-- The network queries of `authChannelProtocol`: the routed queries of its embedded key
registration `fauth D.key`, and the queries of the wire. -/
abbrev AuthChanNetQ : Type := RoutedNetQ 2 AuthInput AuthBackdoor ⊕ AuthWireQ

/-- The network replies of `authChannelProtocol`: the routed replies of its embedded key
registration `fauth D.key`, and the pair on the wire. -/
abbrev AuthChanNetR : Type :=
  RoutedNetR (List Bool) (Option (List Bool)) ⊕ Option (List Bool × List Bool)

/-! ### Programs of a party over the signature functionality -/

/-- A deterministic program of one party over the signature functionality `fsig`: it stops with a
result, or it gives `fsig` the input `x` and continues with the reply. The steps of the honest
parties of `authChannelProtocol` are such programs, so that the protocol (`SigScript.program`) and
the simulator (`SigScript.run`) execute one definition. -/
inductive SigScript (σ : Type) : Type
  | done (result : σ)
  | call (x : SigInput) (next : Option SigOutput → SigScript σ)

/-- The script as a program of party `i` that calls the party port of `fsig`. -/
@[expose] def SigScript.program {σ : Type} (i : Fin 2) :
    SigScript σ → ProbOracleComp (partySpec 2 SigInput SigOutput) σ
  | .done s => pure s
  | .call x next =>
    ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput) (i, x) >>= fun r =>
      (next r).program i

/-- The script of party `i` as a function of the state of `fsig`: every call is answered by the
party step `fsigOnInput i`. -/
@[expose] def SigScript.run {σ : Type} (i : Fin 2) : SigScript σ → SigState → σ × SigState
  | .done s, e => (s, e)
  | .call x next, e => (next (fsigOnInput i x e).1).run i (fsigOnInput i x e).2

/-! ### The protocol -/

/-- The state of `authChannelProtocol`: the embedded key registration `fauth`, the sender's
progress, the wire, and the receiver's progress. -/
structure AuthChanState : Type where
  /-- The embedded key-registration channel `fauth`, which carries the sender's public key. -/
  reg : AuthState
  /-- The message the sender has recorded, if any. -/
  pending : Option (List Bool) := none
  /-- Whether the sender has obtained its key, registered it and asked for the signature. -/
  keyed : Bool := false
  /-- The pair of a message and a signature that the sender has put on the wire. -/
  wire : Option (List Bool × List Bool) := none
  /-- The message of the delivered pair whose verification the receiver has requested. -/
  candidate : Option (List Bool) := none
  /-- The message the receiver has accepted. -/
  latched : Option (List Bool) := none
  deriving DecidableEq, Repr

/-- The normal form of a protocol state at security parameter `κ`: the key registration stores
`κ`, a registered word outside the key domain empties the registration, messages outside the
message domain are dropped, and so is a pair on the wire outside the domains. Every honest-party,
registration, and wire activation of `authChannelProtocol` applies `clean D κ` before reading or
stepping the protocol state (a corrupted-party input returns the state unchanged). -/
@[expose] def AuthChanState.clean (D : AuthChanDomains) (κ : ℕ) (s : AuthChanState) :
    AuthChanState where
  reg := { secParam := κ, slot := if s.reg.slot.msg.all (D.key κ) then s.reg.slot else {} }
  pending := s.pending.filter (D.msg κ)
  keyed := s.keyed
  wire := s.wire.filter fun w => D.msg κ w.1 && D.sig κ w.2
  candidate := s.candidate.filter (D.msg κ)
  latched := s.latched.filter (D.msg κ)

/-- The normal form is idempotent. -/
theorem AuthChanState.clean_clean (D : AuthChanDomains) (κ : ℕ) (s : AuthChanState) :
    (s.clean D κ).clean D κ = s.clean D κ := by
  obtain ⟨⟨κr, ⟨key, released⟩⟩, pending, keyed, wire, candidate, latched⟩ := s
  simp only [AuthChanState.clean, Option.filter_filter, Bool.and_self]
  cases key with
  | none => rfl
  | some pk => by_cases hk : D.key κ pk <;> simp [hk]

/-- The message that the input `x` makes the sender record: the message of `send m` if it is valid
and no message is recorded yet. -/
@[expose] def AuthChanState.fresh (D : AuthChanDomains) (κ : ℕ) (x : AuthInput)
    (s : AuthChanState) : Option (List Bool) :=
  match x with
  | .send m => if s.pending.isNone && D.msg κ m then some m else none
  | .recv => none

/-- The sender's activation on the input `x`: when the input makes it record a message, it asks
`fsig` to generate its key. This is the only call an honest party makes outside the steps that the
adversary schedules. -/
@[expose] def AuthChanState.onSend (D : AuthChanDomains) (κ : ℕ) (x : AuthInput)
    (s : AuthChanState) : SigScript AuthChanState :=
  match s.fresh D κ x with
  | some m => .call .keyGen fun _ => .done { s with pending := some m }
  | none => .done s

/-- The receiver's output on the input `x`: the accepted message on `recv`. -/
@[expose] def AuthChanState.output (x : AuthInput) (s : AuthChanState) : Option (List Bool) :=
  match x with
  | .recv => s.latched
  | .send _ => none

/-- The sender registers the key `pk` with the embedded key-registration channel `fauth D.key`,
which records it if it is in the key domain, and notes that it has its key. -/
@[expose] def AuthChanState.register (D : AuthChanDomains) (pk : List Bool) (s : AuthChanState) :
    AuthChanState :=
  { s with reg := (AuthState.input D.key 0 (.send pk) s.reg).2, keyed := true }

/-- The sender's scheduled step, once it has recorded a message `m`. Before it has its key it
polls `fsig` for the key; with the key it registers it and asks for the signature on `m`.
Afterwards, while the wire is empty, it polls for the signature and puts `m` with a signature of
the signature domain on the wire. -/
@[expose] def AuthChanState.senderTick (D : AuthChanDomains) (κ : ℕ) (s : AuthChanState) :
    SigScript AuthChanState :=
  match s.pending with
  | none => .done s
  | some m =>
    if s.keyed then
      if s.wire.isNone then
        .call .pollSign fun r =>
          match r with
          | some (.signature σ) => .done (if D.sig κ σ then { s with wire := some (m, σ) } else s)
          | _ => .done s
      else .done s
    else
      .call .pollKey fun r =>
        match r with
        | some (.key pk) => .call (.sign m) fun _ => .done (s.register D pk)
        | _ => .done s

/-- The receiver's step when the pair `(m, σ)` is delivered to it: if it has accepted no message,
no verification is outstanding, `m` is a valid message and the key registration has released a
key `pk`, it asks `fsig` to verify `σ` on `m` under `pk`. -/
@[expose] def AuthChanState.onDeliver (D : AuthChanDomains) (κ : ℕ) (m σ : List Bool)
    (s : AuthChanState) : SigScript AuthChanState :=
  match s.reg.slot.read with
  | some pk =>
    if s.latched.isNone && s.candidate.isNone && D.msg κ m then
      .call (.verify pk m σ) fun _ => .done { s with candidate := some m }
    else .done s
  | none => .done s

/-- The receiver's scheduled step while a verification is outstanding: it polls `fsig` for the
verdict, accepts the message on `true` and drops it on `false`. -/
@[expose] def AuthChanState.receiverTick (s : AuthChanState) : SigScript AuthChanState :=
  match s.candidate with
  | some m =>
    if s.latched.isNone then
      .call .pollVerify fun r =>
        match r with
        | some (.verified true) => .done { s with latched := some m, candidate := none }
        | some (.verified false) => .done { s with candidate := none }
        | _ => .done s
    else .done s
  | none => .done s

/-- The step of the honest party `w.party` that the wire query `w` schedules. -/
@[expose] def AuthChanState.onWire (D : AuthChanDomains) (κ : ℕ) (w : AuthWireQ)
    (s : AuthChanState) : SigScript AuthChanState :=
  match w with
  | .read => .done s
  | .deliver m σ => s.onDeliver D κ m σ
  | .tickSender => s.senderTick D κ
  | .tickReceiver => s.receiverTick

/-- The reply to the wire query `w`: the pair on the wire for `read`, and nothing otherwise. -/
@[expose] def AuthChanState.wireReply (w : AuthWireQ) (s : AuthChanState) :
    Option (List Bool × List Bool) :=
  match w with
  | .read => s.wire
  | _ => none

/-- The authenticated-channel protocol in the hybrid model of the signature functionality `fsig`:
two parties, static corruption, one message, pull model.

* The sender `0` records the first valid message and asks `fsig` to generate its key
  (`AuthChanState.onSend`). Every other input of the sender does nothing.
* The receiver `1` returns the message it has accepted (`AuthChanState.output`).
* The network port carries the routed network port of the embedded key-registration channel
  `fauth D.key`, and the wire: the adversary reads the pair on it, delivers a pair to the
  receiver, and schedules the steps of the sender and of the receiver (`AuthChanState.onWire`).
* The program of a corrupted party is not run: its activation returns `none`, and a wire query
  that schedules its step does nothing.

This is a construction of this library, composed with `fsig` by `compose`. -/
@[expose] def authChannelProtocol (D : AuthChanDomains) :
    HybridProtocol 2 AuthInput (List Bool) AuthChanNetQ AuthChanNetR SigInput SigOutput :=
  fun κ C =>
    { State := AuthChanState
      init := pure { reg := { secParam := κ } }
      handle
        | .inl (i, x) => fun s =>
            if i ∈ C then pure ((none : Option (List Bool)), s)
            else if i = 0 then
              (fun s' => ((none : Option (List Bool)), s')) <$>
                ((s.clean D κ).onSend D κ x).program 0
            else pure ((s.clean D κ).output x, s.clean D κ)
        | .inr (.inl q) => fun s =>
            (fun y => ((Sum.inl y.1 : AuthChanNetR), { s.clean D κ with reg := y.2 })) <$>
              ProbOracleComp.sample (((fauth D.key).routedStep C q).run (s.clean D κ).reg)
        | .inr (.inr w) => fun s =>
            if w.party ∈ C then
              pure ((Sum.inr ((s.clean D κ).wireReply w) : AuthChanNetR), s.clean D κ)
            else
              (fun s' => ((Sum.inr ((s.clean D κ).wireReply w) : AuthChanNetR), s')) <$>
                ((s.clean D κ).onWire D κ w).program w.party }

/-! ### One activation as a function of the two states -/

/-- An activation of the honest sender of the protocol over `fsig` on the input `x`: the next
states of the protocol and of `fsig`. The sender's output is always `none`. -/
@[expose] def authChanSend (D : AuthChanDomains) (κ : ℕ) (x : AuthInput) :
    AuthChanState × SigState → AuthChanState × SigState
  | (p, e) => ((p.clean D κ).onSend D κ x).run 0 e

/-- A wire activation of the protocol over `fsig` from a state in normal form, for corrupted
parties `C`: the step of the party that the query schedules, if that party is honest. -/
@[expose] def authWireStep (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2)) (w : AuthWireQ) :
    AuthChanState × SigState → AuthChanState × SigState
  | (p, e) => if w.party ∈ C then (p, e) else (p.onWire D κ w).run w.party e

/-- A network activation of the protocol over `fsig`, for corrupted parties `C`, as a function of
the state of the protocol and the state of `fsig`: the query goes to the embedded key
registration `fauth D.key` (via `authRouted`), to the wire, or to `fsig` behind its routing. The
simulator applies the same function to its copies of the two states. -/
@[expose] def authChanStep (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2)) :
    AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ → AuthChanState × SigState →
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) × (AuthChanState × SigState)
  | .inl (.inl q), (p, e) =>
    (.inl (.inl (authRouted D.key C q (p.clean D κ).reg).1),
      ({ p.clean D κ with reg := (authRouted D.key C q (p.clean D κ).reg).2 }, e))
  | .inl (.inr w), (p, e) =>
    (.inl (.inr ((p.clean D κ).wireReply w)), authWireStep D κ C w (p.clean D κ, e))
  | .inr b, (p, e) => (.inr (sigRoutedNet C b e).1, (p, (sigRoutedNet C b e).2))

/-! ### The simulator -/

/-- The adversary's queries to the composed protocol `compose (authChannelProtocol D)
fsig.toProtocol` behind static-corruption routing: inputs to corrupted parties, queries to the
network port of the protocol, and routed queries to `fsig`. -/
abbrev AuthChanRealQ : Type :=
  RoutedNetQ 2 AuthInput (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)

/-- The replies to `AuthChanRealQ`. -/
abbrev AuthChanRealR : Type :=
  RoutedNetR (List Bool) (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR)

/-- The state of the simulator `authChannelSim`: its own copies of the state of the protocol and
of the state of `fsig`, as the adversary has driven them so far. -/
abbrev AuthChanSimState : Type := AuthChanState × SigState

/-- Bring the copies up to date with the word `w` that `fauth` has recorded. With an honest
sender this is the sender's activation on `send m` applied to the copies: if the copy has not
recorded a message yet, it records the word, and the copy of `fsig` receives the sender's request
for a key. The copy of the protocol state is returned in normal form. -/
@[expose] def authChanObserve (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (w : Option (List Bool)) : AuthChanSimState → AuthChanSimState
  | (p, e) =>
    match w with
    | some m => if (0 : Fin 2) ∈ C then (p.clean D κ, e) else authChanSend D κ (.send m) (p, e)
    | none => (p.clean D κ, e)

/-- The calls with which the simulator brings `fauth` up to date with its copies, once the copy
of an honest receiver has accepted the message `m`: it has the word released; if the sender is
corrupted it first submits `m` as the sender. Every call is harmless when repeated. -/
@[expose] def authChanFlush (C : Finset (Fin 2)) :
    AuthChanSimState → List (RoutedNetQ 2 AuthInput AuthBackdoor)
  | (p, _) =>
    match p.latched with
    | some m =>
      if (1 : Fin 2) ∈ C then []
      else if (0 : Fin 2) ∈ C then [.inl (0, .send m), .inr .release]
      else [.inr .release]
    | none => []

/-- The recorded word in a reply of the routed network port of `fauth`. -/
@[expose] def authLeaked : RoutedNetR (List Bool) (Option (List Bool)) → Option (List Bool)
  | .inr w => w
  | .inl _ => none

/-- The simulator for `authChannelProtocol` over `fsig` against `fauth`. It keeps copies of the
state of the protocol and of the state of `fsig` and answers every network query from the copies,
so the adversary sees the same interface as in the protocol. An input for a corrupted party is
answered `none`, as the protocol does. On every other query it

1. reads the word that `fauth` has recorded and brings the copies up to date with it
   (`authChanObserve`): this is the one step of an honest party that it could not see;
2. applies to the copies the function `authChanStep`, which the protocol over `fsig` applies to
   its state on the same query;
3. brings `fauth` up to date with the copies (`authChanFlush`): once the copy of an honest
   receiver has accepted a message, the word is released, after the simulator has submitted it
   for a corrupted sender. -/
@[expose] def authChannelSim (D : AuthChanDomains) :
    Adversary 2 AuthChanRealQ AuthChanRealR (RoutedNetQ 2 AuthInput AuthBackdoor)
      (RoutedNetR (List Bool) (Option (List Bool))) :=
  fun κ C =>
    { State := AuthChanSimState
      init := pure ({ reg := { secParam := κ } }, { signerCorrupt := decide ((0 : Fin 2) ∈ C) })
      handle
        | .inl _ => fun s => pure (.inl none, s)
        | .inr a => fun s => do
            let w ← authLeaked <$> queryNet (.inr .leak)
            let y := authChanStep D κ C a (authChanObserve D κ C w s)
            padCallAll (authChanFlush C y.2)
            pure (.inr y.1, y.2) }

end Cslib.Crypto.Protocols.UC
