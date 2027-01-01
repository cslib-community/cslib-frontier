/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.Functionality.DuplexChannel
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Plain-Model Unauthenticated Duplex Channel Protocols (Definitions)

Defines the unauthenticated two-party network interface (`DuplexNetQ`, `DuplexNetR`), finite
relay schedules (`DuplexRelayStep`), independent plain-model two-party duplex protocols
(`PlainDuplexParty`, `PlainDuplexPartyState`, `PlainDuplexProtocol`,
`PlainDuplexProtocol.toProtocol`), and honest-relay delivery semantics (`honestDuplexStep`,
`honestDuplexRun`, `deliverGame`, `deliverProb`) targeting `fauthDuplex` from
`CslibFrontier/Crypto/Protocols/UC/Functionality/DuplexChannel.lean`.

There is no shared state, CRS, PKI, pre-shared key, or authenticated channel: party `0` and
party `1` initialize and step completely independently, communicating solely through the
adversary-controlled unauthenticated network (`recv i` pops party `i`'s pending outgoing message;
`deliver i m` injects an arbitrary message `m` into party `i`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DuplexChannel.DuplexNetQ`: unauthenticated network queries `recv i`
  and `deliver i m`.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.DuplexNetR`: unauthenticated network replies `msg m?`
  and `ack`.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.DuplexRelayStep`: single step of a deterministic
  two-party relay schedule (`input i` or `relay src`).
* `Cslib.Crypto.Protocols.UC.DuplexChannel.PlainDuplexParty`: independent party machine without
  shared setup.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.PlainDuplexPartyState`: wrapped party state with a
  pending outgoing message slot and write-once received output slot.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.PlainDuplexProtocol`: pair of independent parties plus
  a fixed finite relay schedule.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.DuplexPairState`: 2-field pair of independent party
  states with `O(1)` `get`/`set` operations.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.honestDuplexRun`: honest-relay execution returning the
  receiver's final polled output.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.deliverGame`: Boolean game testing whether the receiver
  outputs `some w`.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.deliverProb`: probability that `deliverGame` outputs
  `true`.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.DuplexEnv`,
  `Cslib.Crypto.Protocols.UC.DuplexChannel.DuplexProg`,
  `Cslib.Crypto.Protocols.UC.DuplexChannel.DuplexAdv`: UC environment, program, and adversary
  abbreviations.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.honestRelayLoop`,
  `Cslib.Crypto.Protocols.UC.DuplexChannel.honestDuplexEnv`: honest-relay UC environment.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.mitmRelayLoop`,
  `Cslib.Crypto.Protocols.UC.DuplexChannel.mitmBody`,
  `Cslib.Crypto.Protocols.UC.DuplexChannel.mitmForgeEnv`,
  `Cslib.Crypto.Protocols.UC.DuplexChannel.mitmTamperEnv`: MITM relay loop and environments.

## Main results

* `Cslib.Crypto.Protocols.UC.DuplexChannel.isQueryBounded_initState`: call budget for
  `PlainDuplexParty.initState`.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.isQueryBounded_stepInput`: call budget for
  `PlainDuplexParty.stepInput`.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.isQueryBounded_stepDeliver`: call budget for
  `PlainDuplexParty.stepDeliver`.
-/

namespace Cslib.Crypto.Protocols.UC.DuplexChannel

open scoped NNReal

/-! ### Unauthenticated network and relay schedule -/

/-- Unauthenticated network queries for a two-party plain-model duplex protocol: `recv i` pops
party `i`'s pending outgoing message, and `deliver i m` injects an arbitrary message `m` to
party `i`. -/
public inductive DuplexNetQ (Msg : Type) : Type
  /-- Pop and clear party `i`'s pending outgoing message slot. -/
  | recv (i : Fin 2)
  /-- Deliver an adversary-chosen message `m` to party `i`. -/
  | deliver (i : Fin 2) (m : Msg)
  deriving DecidableEq, Repr

/-- Unauthenticated network replies matching `DuplexNetQ`. -/
public inductive DuplexNetR (Msg : Type) : Type
  /-- Reply to `recv`: the popped message, if any. -/
  | msg (m : Option Msg)
  /-- Acknowledgement reply to `deliver`. -/
  | ack
  deriving DecidableEq, Repr

/-- One step of a finite deterministic two-party relay schedule: activate party `i` with its
scheduled `AuthInput`, or pop party `src`'s pending message and deliver it to `1 - src`. -/
public inductive DuplexRelayStep : Type
  /-- Activate party `i` with its scheduled input. -/
  | input (i : Fin 2)
  /-- Pop party `src`'s pending message and deliver it to peer `1 - src` if present. -/
  | relay (src : Fin 2)
  deriving DecidableEq, Repr

/-! ### Independent plain-model party machines -/

/-- One independent plain-model duplex party machine with no shared randomness or setup. -/
public structure PlainDuplexParty (Msg : Type) : Type 1 where
  /-- Private local state of the party. -/
  State : Type
  /-- Independent initialization at security parameter `kappa`. -/
  init : ℕ → ProbComp State
  /-- Transition on local party input `x : AuthInput`, returning an optional output message,
  optional outgoing network message, and next private state. -/
  onInput : ℕ → AuthInput → State → ProbComp (Option (List Bool) × Option Msg × State)
  /-- Transition on an unauthenticated incoming network message `m`. -/
  onDeliver : ℕ → Msg → State → ProbComp (Option (List Bool) × Option Msg × State)

/-- Wrapped local state of a `PlainDuplexParty`: private state, pending outgoing network message,
and write-once received output slot (matching the non-consuming `recv` poll of `fauthDuplex`). -/
public structure PlainDuplexPartyState {Msg : Type} (P : PlainDuplexParty Msg) : Type where
  /-- Underlying party-machine state. -/
  inner : P.State
  /-- Most recent unsent outgoing network message awaiting `recv`. -/
  pending : Option Msg := none
  /-- Write-once received output word latched upon first emission. -/
  outMsg : Option (List Bool) := none

/-- Per-activation call budget for a plain-model party machine at security parameter `kappa`. -/
@[expose] public def PlainDuplexParty.IsBounded {Msg : Type} (P : PlainDuplexParty Msg)
    (κ t : ℕ) : Prop :=
  (P.init κ).IsQueryBounded t ∧
    (∀ x s, (P.onInput κ x s).IsQueryBounded t) ∧
    (∀ m s, (P.onDeliver κ m s).IsQueryBounded t)

/-- Initialize a wrapped party state independently at security parameter `kappa`. -/
@[expose] public def PlainDuplexParty.initState {Msg : Type} (P : PlainDuplexParty Msg) (κ : ℕ) :
    ProbComp (PlainDuplexPartyState P) :=
  (fun inner => ({ inner } : PlainDuplexPartyState P)) <$> P.init κ

/-- Apply one `onInput` transition: latch `outMsg` write-once, update `pending`, return `none` on
`send _` (matching `fauthDuplex`) and the latched `outMsg` on `recv`. -/
@[expose] public def PlainDuplexParty.stepInput {Msg : Type} (P : PlainDuplexParty Msg) (κ : ℕ)
    (x : AuthInput) (st : PlainDuplexPartyState P) :
    ProbComp (Option (List Bool) × PlainDuplexPartyState P) := do
  let (o?, m?, inner') ← P.onInput κ x st.inner
  let outMsg' := st.outMsg.orElse (fun _ => o?)
  let pending' := m?.orElse (fun _ => st.pending)
  let reply := match x with
    | .send _ => none
    | .recv => outMsg'
  return (reply, { inner := inner', pending := pending', outMsg := outMsg' })

/-- Apply one `onDeliver` transition: latch `outMsg` write-once and update `pending`. -/
@[expose] public def PlainDuplexParty.stepDeliver {Msg : Type} (P : PlainDuplexParty Msg) (κ : ℕ)
    (m : Msg) (st : PlainDuplexPartyState P) : ProbComp (PlainDuplexPartyState P) := do
  let (o?, m?, inner') ← P.onDeliver κ m st.inner
  let outMsg' := st.outMsg.orElse (fun _ => o?)
  let pending' := m?.orElse (fun _ => st.pending)
  return { inner := inner', pending := pending', outMsg := outMsg' }

/-- Pop and clear a party's pending outgoing network message slot. -/
@[expose] public def PlainDuplexPartyState.popPending {Msg : Type} {P : PlainDuplexParty Msg}
    (st : PlainDuplexPartyState P) : Option Msg × PlainDuplexPartyState P :=
  (st.pending, { st with pending := none })

/-- Call budget for initializing a wrapped party state. -/
public theorem isQueryBounded_initState {Msg : Type} {P : PlainDuplexParty Msg} {κ t : ℕ}
    (hP : P.IsBounded κ t) : (P.initState κ).IsQueryBounded t :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr hP.1

/-- Call budget for stepping a wrapped party state on `AuthInput`. -/
public theorem isQueryBounded_stepInput {Msg : Type} {P : PlainDuplexParty Msg} {κ t : ℕ}
    (hP : P.IsBounded κ t) (x : AuthInput) (st : PlainDuplexPartyState P) :
    (P.stepInput κ x st).IsQueryBounded t :=
  (hP.2.1 x st.inner).bind_pure

/-- Call budget for stepping a wrapped party state on an incoming network message. -/
public theorem isQueryBounded_stepDeliver {Msg : Type} {P : PlainDuplexParty Msg} {κ t : ℕ}
    (hP : P.IsBounded κ t) (m : Msg) (st : PlainDuplexPartyState P) :
    (P.stepDeliver κ m st).IsQueryBounded t :=
  (hP.2.2 m st.inner).bind_pure

/-! ### Plain-model two-party duplex protocol and honest-relay semantics -/

/-- A plain-model two-party duplex protocol: two independent party machines communicating solely
over an unauthenticated network along a fixed finite relay schedule `sched`. -/
public structure PlainDuplexProtocol (Msg : Type) : Type 1 where
  /-- Party `0` machine. -/
  party0 : PlainDuplexParty Msg
  /-- Party `1` machine. -/
  party1 : PlainDuplexParty Msg
  /-- Finite deterministic relay schedule used to evaluate honest message delivery. -/
  sched : List DuplexRelayStep

/-- Select party `i`'s machine from a `PlainDuplexProtocol`. -/
@[expose] public def PlainDuplexProtocol.party {Msg : Type} (P : PlainDuplexProtocol Msg) :
    Fin 2 → PlainDuplexParty Msg
  | 0 => P.party0
  | 1 => P.party1

/-- Per-activation call budget for both parties of a `PlainDuplexProtocol`. -/
@[expose] public def PlainDuplexProtocol.IsBounded {Msg : Type} (P : PlainDuplexProtocol Msg)
    (κ t : ℕ) : Prop :=
  P.party0.IsBounded κ t ∧ P.party1.IsBounded κ t

/-- Extract party `i`'s call budget from `PlainDuplexProtocol.IsBounded`. -/
public theorem PlainDuplexProtocol.IsBounded.party {Msg : Type} {P : PlainDuplexProtocol Msg}
    {κ t : ℕ} (hP : P.IsBounded κ t) (i : Fin 2) : (P.party i).IsBounded κ t := by
  fin_cases i
  · exact hP.1
  · exact hP.2

/-- Pair of independent party states for `P` (stored directly in two fields for `O(1)` access). -/
public structure DuplexPairState {Msg : Type} (P : PlainDuplexProtocol Msg) : Type where
  /-- Local state of party `0`. -/
  party0 : PlainDuplexPartyState P.party0
  /-- Local state of party `1`. -/
  party1 : PlainDuplexPartyState P.party1

/-- Read party `i`'s state from a `DuplexPairState`. -/
@[expose] public def DuplexPairState.get {Msg : Type} {P : PlainDuplexProtocol Msg}
    (s : DuplexPairState P) : (i : Fin 2) → PlainDuplexPartyState (P.party i)
  | 0 => s.party0
  | 1 => s.party1

/-- Replace party `i`'s state in a `DuplexPairState`. -/
@[expose] public def DuplexPairState.set {Msg : Type} {P : PlainDuplexProtocol Msg}
    (s : DuplexPairState P) : (i : Fin 2) → PlainDuplexPartyState (P.party i) → DuplexPairState P
  | 0, t => { s with party0 := t }
  | 1, t => { s with party1 := t }

/-- Two `DuplexPairState`s are equal if both party states agree. -/
public theorem DuplexPairState.ext {Msg : Type} {P : PlainDuplexProtocol Msg}
    {x y : DuplexPairState P} (h0 : x.party0 = y.party0) (h1 : x.party1 = y.party1) : x = y := by
  rcases x with ⟨_, _⟩
  rcases y with ⟨_, _⟩
  subst h0 h1
  rfl

/-- Reading party `0`'s state returns `party0`. -/
@[simp] public theorem DuplexPairState.get_zero {Msg : Type} {P : PlainDuplexProtocol Msg}
    (s : DuplexPairState P) : s.get 0 = s.party0 := rfl

/-- Reading party `1`'s state returns `party1`. -/
@[simp] public theorem DuplexPairState.get_one {Msg : Type} {P : PlainDuplexProtocol Msg}
    (s : DuplexPairState P) : s.get 1 = s.party1 := rfl

/-- Updating party `0`'s state replaces `party0`. -/
@[simp] public theorem DuplexPairState.set_zero {Msg : Type} {P : PlainDuplexProtocol Msg}
    (s : DuplexPairState P) (t : PlainDuplexPartyState P.party0) :
    s.set 0 t = { s with party0 := t } := rfl

/-- Updating party `1`'s state replaces `party1`. -/
@[simp] public theorem DuplexPairState.set_one {Msg : Type} {P : PlainDuplexProtocol Msg}
    (s : DuplexPairState P) (t : PlainDuplexPartyState P.party1) :
    s.set 1 t = { s with party1 := t } := rfl

/-- Updating party `i`'s state and reading it back yields the new state. -/
@[simp] public theorem DuplexPairState.get_set_self {Msg : Type} {P : PlainDuplexProtocol Msg}
    (s : DuplexPairState P) (i : Fin 2) (t : PlainDuplexPartyState (P.party i)) :
    (s.set i t).get i = t := by
  fin_cases i <;> rfl

/-- Updating party `i`'s state leaves the other party `j != i`'s state unchanged. -/
@[simp] public theorem DuplexPairState.get_set_of_ne {Msg : Type} {P : PlainDuplexProtocol Msg}
    (s : DuplexPairState P) {i j : Fin 2} (h : j ≠ i)
    (t : PlainDuplexPartyState (P.party i)) : (s.set i t).get j = s.get j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

/-- Overwriting party `i`'s state twice keeps only the second state. -/
@[simp] public theorem DuplexPairState.set_set_self {Msg : Type} {P : PlainDuplexProtocol Msg}
    (s : DuplexPairState P) (i : Fin 2) (t₁ t₂ : PlainDuplexPartyState (P.party i)) :
    (s.set i t₁).set i t₂ = s.set i t₂ := by
  fin_cases i <;> rfl

/-- Updating distinct parties `i != j` commutes. -/
public theorem DuplexPairState.set_comm {Msg : Type} {P : PlainDuplexProtocol Msg}
    (s : DuplexPairState P) {i j : Fin 2} (h : i ≠ j)
    (ti : PlainDuplexPartyState (P.party i)) (tj : PlainDuplexPartyState (P.party j)) :
    (s.set i ti).set j tj = (s.set j tj).set i ti := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

/-- Embed a plain-model two-party duplex protocol into a UC `Protocol` over the unauthenticated
network `(DuplexNetQ Msg, DuplexNetR Msg)`. Parties have disjoint state and initialize
independently; corrupted-party slots return trivial replies. -/
@[expose] public def PlainDuplexProtocol.toProtocol {Msg : Type} (P : PlainDuplexProtocol Msg) :
    Protocol 2 AuthInput (List Bool) (DuplexNetQ Msg) (DuplexNetR Msg) :=
  fun κ C => {
    State := DuplexPairState P
    init := do
      let s0 ← (P.party 0).initState κ
      let s1 ← (P.party 1).initState κ
      return ⟨s0, s1⟩
    handle
      | .inl (i, x) => fun s =>
          if i ∈ C then pure (none, s)
          else do
            let (o, si') ← ProbOracleComp.sample ((P.party i).stepInput κ x (s.get i))
            return (o, s.set i si')
      | .inr (.recv i) => fun s =>
          if i ∈ C then pure (.msg none, s)
          else
            let (m, si') := (s.get i).popPending
            pure (.msg m, s.set i si')
      | .inr (.deliver i m) => fun s =>
          if i ∈ C then pure (.ack, s)
          else do
            let si' ← ProbOracleComp.sample ((P.party i).stepDeliver κ m (s.get i))
            return (.ack, s.set i si')
  }

/-- Execute one step of `DuplexRelayStep` on a pair of independent honest party states. -/
@[expose] public def honestDuplexStep {Msg : Type} (P : PlainDuplexProtocol Msg) (κ : ℕ)
    (inp : Fin 2 → AuthInput) (step : DuplexRelayStep) (s : DuplexPairState P) :
    ProbComp (DuplexPairState P) :=
  match step with
  | .input i => do
    let (_, si') ← (P.party i).stepInput κ (inp i) (s.get i)
    return s.set i si'
  | .relay src =>
    let (m?, sSrc') := (s.get src).popPending
    let s₁ := s.set src sSrc'
    match m? with
    | none => pure s₁
    | some m => do
      let sDst' ← (P.party (1 - src)).stepDeliver κ m (s₁.get (1 - src))
      return s₁.set (1 - src) sDst'

/-- Execute a finite list of `DuplexRelayStep`s sequentially on honest party states. -/
@[expose] public def honestDuplexLoop {Msg : Type} (P : PlainDuplexProtocol Msg) (κ : ℕ)
    (inp : Fin 2 → AuthInput) : List DuplexRelayStep → DuplexPairState P →
    ProbComp (DuplexPairState P)
  | [], s => pure s
  | step :: rest, s => honestDuplexStep P κ inp step s >>= honestDuplexLoop P κ inp rest

/-- Full honest-relay execution along `P.sched`: initialize both parties independently, execute
`P.sched` with inputs `inp`, then poll receiver `1 - dir` with `AuthInput.recv`. -/
@[expose] public def honestDuplexRun {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : Fin 2 → AuthInput) (κ : ℕ) : ProbComp (Option (List Bool)) := do
  let s0 ← (P.party 0).initState κ
  let s1 ← (P.party 1).initState κ
  let sEnd ← honestDuplexLoop P κ inp P.sched ⟨s0, s1⟩
  let (out, _) ← (P.party (1 - dir)).stepInput κ .recv (sEnd.get (1 - dir))
  return out

/-- Boolean game testing whether receiver `1 - dir` outputs `some w` in `honestDuplexRun`. -/
@[expose] public noncomputable def deliverGame {Msg : Type} (P : PlainDuplexProtocol Msg)
    (dir : Fin 2) (inp : Fin 2 → AuthInput) (w : List Bool) (κ : ℕ) : Game :=
  ((fun x => decide (x = some w)) <$> honestDuplexRun P dir inp κ).eval

/-- Probability that receiver `1 - dir` outputs `some w` in `honestDuplexRun`. -/
@[expose] public noncomputable def deliverProb {Msg : Type} (P : PlainDuplexProtocol Msg)
    (dir : Fin 2) (inp : Fin 2 → AuthInput) (w : List Bool) (κ : ℕ) : ℝ≥0 :=
  Game.succProbability (deliverGame P dir inp w κ)

/-- Standard one-way input assignment: sender `dir` receives `send w` and receiver `1 - dir`
receives `recv`. -/
@[expose] public def duplexInputs (dir : Fin 2) (w : List Bool) : Fin 2 → AuthInput :=
  fun i => if i = dir then .send w else .recv

/-! ### UC environments and MITM relay loop -/

/-- Environment type facing a `PlainDuplexProtocol` or `fauthDuplex` through a routed network. -/
public abbrev DuplexEnv (Msg : Type) :=
  Environment 2 AuthInput (List Bool)
    (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
    (RoutedNetR (List Bool) (DuplexNetR Msg))

/-- Execution-program type for `DuplexEnv`. -/
public abbrev DuplexProg (Msg : Type) (α : Type) :=
  ProbOracleComp
    (execSpec 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg))) α

/-- Adversary type matching `fauthDuplex` and the unauthenticated network interface. -/
public abbrev DuplexAdv (Msg : Type) :=
  ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
    (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
    (RoutedNetR (List Bool) (DuplexNetR Msg))

/-- Relay loop driving both real parties along `sched` using `inp`. -/
@[expose] public def honestRelayLoop {Msg : Type} (inp : Fin 2 → AuthInput) :
    List DuplexRelayStep → DuplexProg Msg Unit
  | [] => pure ()
  | .input i :: rest => do
    let _ ← queryParty i (inp i)
    honestRelayLoop inp rest
  | .relay src :: rest => do
    let r ← queryAdv (.inr (.recv src))
    match r with
    | .inr (.msg (some m)) =>
      let _ ← queryAdv (.inr (.deliver (1 - src) m))
      honestRelayLoop inp rest
    | _ => honestRelayLoop inp rest

/-- Honest-relay UC environment at `C = empty`: drives both real parties along `sched` using
`inp kappa`, relays messages between them, then polls receiver `1 - dir` and outputs
`decide (out = some (w kappa))`. -/
@[expose] public def honestDuplexEnv {Msg : Type} (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) (sched : List DuplexRelayStep) :
    DuplexEnv Msg := fun κ _ => do
  honestRelayLoop (inp κ) sched
  let out ← queryParty (1 - dir) AuthInput.recv
  return decide (out = some (w κ))

/-- Execute a relay schedule against real peer `1 - dir` while simulating sender `dir` locally
in state `stS`. -/
@[expose] public def mitmRelayLoop {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (κ : ℕ) (inp : Fin 2 → AuthInput) :
    List DuplexRelayStep → PlainDuplexPartyState (P.party dir) → DuplexProg Msg Unit
  | [], _ => pure ()
  | .input i :: rest, stS =>
    if i = dir then do
      let (_, stS') ← ProbOracleComp.sample ((P.party dir).stepInput κ (inp dir) stS)
      mitmRelayLoop P dir κ inp rest stS'
    else do
      let _ ← queryParty (1 - dir) (inp (1 - dir))
      mitmRelayLoop P dir κ inp rest stS
  | .relay src :: rest, stS =>
    if src = dir then
      let (m?, stS') := stS.popPending
      match m? with
      | none => mitmRelayLoop P dir κ inp rest stS'
      | some m => do
        let _ ← queryAdv (.inr (.deliver (1 - dir) m))
        mitmRelayLoop P dir κ inp rest stS'
    else do
      let r ← queryAdv (.inr (.recv (1 - dir)))
      match r with
      | .inr (.msg (some m)) =>
        let stS' ← ProbOracleComp.sample ((P.party dir).stepDeliver κ m stS)
        mitmRelayLoop P dir κ inp rest stS'
      | _ => mitmRelayLoop P dir κ inp rest stS

/-- Shared MITM body: independently initialize a local copy of sender `dir`, run
`mitmRelayLoop`, poll real receiver `1 - dir` with `recv`, and test equality with `some w`. -/
@[expose] public def mitmBody {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (κ : ℕ) (inp : Fin 2 → AuthInput) (w : List Bool) : DuplexProg Msg Bool := do
  let stS ← ProbOracleComp.sample ((P.party dir).initState κ)
  mitmRelayLoop P dir κ inp P.sched stS
  let out ← queryParty (1 - dir) .recv
  return decide (out = some w)

/-- Unauthenticated-forgery MITM environment (`C = empty`): never sends on real party `dir`,
simulates sender `dir` locally against real receiver `1 - dir`, and checks for `some (w kappa)`. -/
@[expose] public def mitmForgeEnv {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) : DuplexEnv Msg := fun κ _ =>
  mitmBody P dir κ (inp κ) (w κ)

/-- Active message-substitution MITM environment (`C = empty`): first sends `w0 kappa` on real
honest sender `dir`, then ignores party `dir` and runs the local sender simulation against real
receiver `1 - dir`, checking for `some (w1 kappa)`. -/
@[expose] public def mitmTamperEnv {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool) : DuplexEnv Msg :=
  fun κ _ => do
    let _ ← queryParty dir (AuthInput.send (w₀ κ))
    mitmBody P dir κ (inp κ) (w₁ κ)

end Cslib.Crypto.Protocols.UC.DuplexChannel
