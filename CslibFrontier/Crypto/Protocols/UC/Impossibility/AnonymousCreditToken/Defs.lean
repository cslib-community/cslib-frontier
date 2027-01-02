/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Core

/-!
# Sender-Tagged Plain-Network ACT Protocols and Spend-Linking Environments

This module defines the network model, protocol class, and attack environments for the plain-model
UC impossibility of the ideal anonymous credit token functionality `fact`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken.lean`), proved in
`CslibFrontier/Crypto/Protocols/UC/Impossibility/AnonymousCreditToken.lean`.

## Model

* **Protocol class (`PlainACTProtocol`).** Every party `i : Fin (n + 1)` (issuer `0`, clients
  `i != 0`) runs its own local transition `onInput` on `fact`'s exact party interface
  `(ACTInput, ACTOutput n)` and its own receive transition `onRecv`; each activation updates only
  the activated party's local state and emits a list of `(destination, message)` packets. The
  initial local states are drawn jointly by `init`, so correlated setup (CRS- or PKI-style keys) is
  permitted; the plain model is the special case of independent initialization.
* **Network (`PlainACTState.net`).** Emitted packets are appended to a pending list, tagged with the
  emitting party as sender (`Packet.src`). The network adversary sees only routing headers
  `(src, dst)` (`PlainACTNetQ.headers`), never message contents, and schedules delivery
  (`PlainACTNetQ.deliver dst idx`), which removes packet `idx` from the pending list and activates
  its destination. Channels are thus private, authenticated, and adversarially scheduled; there is
  no anonymous-ingress hybrid (mix, anonymous channel, or trusted relay functionality).
* **Multi-session.** There are no write-once slots: every activation appends fresh packets and
  every delivery removes exactly the delivered packet, so arbitrarily many issuances and spends can
  be interleaved (see the closed two-session witness at the end of
  `CslibFrontier/Crypto/Protocols/UC/Impossibility/AnonymousCreditToken.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.ACT.Packet`, `PlainACTProtocol`, `PlainACTState`, `PlainACTNetQ`,
  `PlainACTNetR`, `applyInput`, `applyRecv`, `plainACTOnInput`, `plainACTOnNet`,
  `PlainACTProtocol.toProtocol`: network
  model and protocol wrapper matching `fact`'s party interface.
* `Cslib.Crypto.Protocols.UC.ACT.issuedPair`, `pollNotes`, `spendProbeStage`, `spendProbeEnv`,
  `spendDeliverStage`, `spendDeliverEnv`, `onIssued`, `IssueOnlyQuery`, `AvoidsQuery`:
  spend-linking and delivery-completeness environments and their query guards.
* `Cslib.Crypto.Protocols.UC.ACT.emitProb`, `deliverProb`: real-world emission and delivery
  probabilities.
-/

namespace Cslib.Crypto.Protocols.UC.ACT

open Cslib.Crypto Cslib.Probability
open scoped NNReal

variable {n : ℕ} {LState Msg : Type}

/-! ### Network model and protocol class -/

/-- A pending packet on the plain point-to-point network, tagged with its sender `src`. -/
public structure Packet (n : ℕ) (Msg : Type) : Type where
  /-- Emitting party (visible to the network adversary). -/
  src : Fin (n + 1)
  /-- Destination party (visible to the network adversary). -/
  dst : Fin (n + 1)
  /-- Payload (hidden from the network adversary). -/
  msg : Msg

/-- A plain-network ACT protocol on `fact`'s party interface with local states `LState` and
payloads `Msg`. Each activation reads and updates only the activated party's local state and emits
`(destination, payload)` packets. -/
public structure PlainACTProtocol (n : ℕ) (LState Msg : Type) : Type where
  /-- Joint initial local states (correlated setup allowed). -/
  init : ℕ → ProbComp (Fin (n + 1) → LState)
  /-- Party-input transition of party `i`: output, new local state, and emitted packets. -/
  onInput : ℕ → Fin (n + 1) → ACTInput → LState →
    ProbComp (Option (ACTOutput n) × LState × List (Fin (n + 1) × Msg))
  /-- Receive transition of party `i` on a payload from `src`: new local state and packets. -/
  onRecv : ℕ → Fin (n + 1) → Fin (n + 1) → Msg → LState →
    ProbComp (LState × List (Fin (n + 1) × Msg))

/-- Global real-world state: all local states and the pending sender-tagged packets. -/
public structure PlainACTState (n : ℕ) (LState Msg : Type) : Type where
  /-- Local state of every party. -/
  loc : Fin (n + 1) → LState
  /-- Pending packets in emission order. -/
  net : List (Packet n Msg)

/-- Network-adversary queries: read routing headers, or deliver packet `idx` to `dst`. -/
public inductive PlainACTNetQ (n : ℕ) : Type
  | headers
  | deliver (dst : Fin (n + 1)) (idx : ℕ)

/-- Network-adversary replies: the `(src, dst)` headers of all pending packets, or `ack`. -/
public inductive PlainACTNetR (n : ℕ) : Type
  | headers (hs : List (Fin (n + 1) × Fin (n + 1)))
  | ack

/-- Tag packets emitted by party `i` with sender `i`. -/
@[expose] public def tagFrom (i : Fin (n + 1)) (out : List (Fin (n + 1) × Msg)) :
    List (Packet n Msg) :=
  out.map fun (d, m) => ⟨i, d, m⟩

/-- Routing headers `(src, dst)` of the pending packets. -/
@[expose] public def headersOf (net : List (Packet n Msg)) : List (Fin (n + 1) × Fin (n + 1)) :=
  net.map fun p => (p.src, p.dst)

/-- Apply party `i`'s `onInput` result: update `i`'s local state and append its packets tagged
with sender `i`. -/
@[expose] public def applyInput (i : Fin (n + 1)) (s : PlainACTState n LState Msg) :
    Option (ACTOutput n) × LState × List (Fin (n + 1) × Msg) →
      Option (ACTOutput n) × PlainACTState n LState Msg
  | (o, l, out) => (o, ⟨Function.update s.loc i l, s.net ++ tagFrom i out⟩)

/-- Apply party `j`'s `onRecv` result after delivering pending packet `idx`: remove the packet,
update `j`'s local state, and append `j`'s packets tagged with sender `j`. -/
@[expose] public def applyRecv (j : Fin (n + 1)) (idx : ℕ) (s : PlainACTState n LState Msg) :
    LState × List (Fin (n + 1) × Msg) → PlainACTNetR n × PlainACTState n LState Msg
  | (l, out) => (.ack, ⟨Function.update s.loc j l, s.net.eraseIdx idx ++ tagFrom j out⟩)

/-- Party-port transition: run party `i`'s `onInput` on its own local state only. -/
@[expose] public def plainACTOnInput (P : PlainACTProtocol n LState Msg) (κ : ℕ) (i : Fin (n + 1))
    (x : ACTInput) (s : PlainACTState n LState Msg) :
    ProbComp (Option (ACTOutput n) × PlainACTState n LState Msg) :=
  applyInput i s <$> P.onInput κ i x (s.loc i)

/-- Network-port transition: `headers` reveals routing headers only; `deliver dst idx` removes
pending packet `idx` if it is addressed to `dst` and runs `dst`'s `onRecv`. -/
@[expose] public def plainACTOnNet (P : PlainACTProtocol n LState Msg) (κ : ℕ) (q : PlainACTNetQ n)
    (s : PlainACTState n LState Msg) : ProbComp (PlainACTNetR n × PlainACTState n LState Msg) :=
  match q with
  | .headers => pure (.headers (headersOf s.net), s)
  | .deliver j idx =>
    match s.net[idx]? with
    | some p =>
      if p.dst = j then applyRecv j idx s <$> P.onRecv κ j p.src p.msg (s.loc j)
      else pure (.ack, s)
    | none => pure (.ack, s)

/-- The UC protocol of a plain-network ACT protocol on `fact`'s party interface. -/
@[expose] public def PlainACTProtocol.toProtocol (P : PlainACTProtocol n LState Msg) :
    Protocol (n + 1) ACTInput (ACTOutput n) (PlainACTNetQ n) (PlainACTNetR n) :=
  fun κ _ =>
    { State := PlainACTState n LState Msg
      init := (fun l => ⟨l, []⟩) <$> P.init κ
      handle := fun q s =>
        match q with
        | .inl (i, x) => ProbOracleComp.sample (plainACTOnInput P κ i x s)
        | .inr q => ProbOracleComp.sample (plainACTOnNet P κ q s) }

/-! ### Spend-linking and delivery-completeness environments -/

/-- Oracle interface of environments facing `PlainACTProtocol.toProtocol` under the dummy adversary
(and `fact` under simulators exposing the same interface). -/
public abbrev PlainACTEnvSpec (n : ℕ) :=
  execSpec (n + 1) ACTInput (ACTOutput n) (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
    (RoutedNetR (ACTOutput n) (PlainACTNetR n))

/-- Run stage `G u1 u2` on successfully issued note handles `(u1, u2)`; output `false` otherwise. -/
@[expose] public def onIssued (G : ℕ → ℕ → ProbOracleComp (PlainACTEnvSpec n) Bool) :
    Option (ℕ × ℕ) → ProbOracleComp (PlainACTEnvSpec n) Bool
  | some (u₁, u₂) => G u₁ u₂
  | none => pure false

/-- Note handles of two finalized successful issuances, read off two `pollIssue` replies. -/
@[expose] public def issuedPair : Option (ACTOutput n) → Option (ACTOutput n) → Option (ℕ × ℕ)
  | some (.issueResult (some u₁)), some (.issueResult (some u₂)) => some (u₁, u₂)
  | _, _ => none

/-- Poll issuance requests `r1` of client `c1` and `r2` of client `c2` and return both note handles
if both issuances succeeded. -/
@[expose] public def pollNotes (c₁ c₂ : Fin (n + 1)) (r₁ r₂ : ℕ) :
    ProbOracleComp (PlainACTEnvSpec n) (Option (ℕ × ℕ)) := do
  let o₁ ← queryParty c₁ (.pollIssue r₁)
  let o₂ ← queryParty c₂ (.pollIssue r₂)
  pure (issuedPair o₁ o₂)

/-- Number of routing headers with sender `c` in a network reply (`0` on any other reply). -/
@[expose] public def senderCount (c : Fin (n + 1)) : RoutedNetR (ACTOutput n) (PlainACTNetR n) → ℕ
  | .inr (.headers hs) => hs.countP fun h => decide (h.1 = c)
  | _ => 0

/-- Spend-linking stage: read headers, let client `c1` (`right = false`) or `c2` (`right = true`)
spend its note with `(ctx, d)`, read headers again, and output whether a new `c1`-sent packet
appeared. -/
@[expose] public def spendProbeStage (c₁ c₂ : Fin (n + 1)) (ctx : List Bool) (d : ℕ) (right : Bool)
    (u₁ u₂ : ℕ) : ProbOracleComp (PlainACTEnvSpec n) Bool := do
  let h₀ ← queryAdv (.inr .headers)
  let _ ← queryParty (if right then c₂ else c₁) (.spendReq (if right then u₂ else u₁) ctx d)
  let h₁ ← queryAdv (.inr .headers)
  pure (decide (senderCount c₁ h₀ < senderCount c₁ h₁))

/-- Spend-linking environment: run the issuance prefix `pre`, poll both issuances, and (if both
succeeded) run `spendProbeStage`. -/
@[expose] public def spendProbeEnv
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (c₁ c₂ : Fin (n + 1)) (ctx : List Bool) (d : ℕ) (right : Bool) :
    Environment (n + 1) ACTInput (ACTOutput n) (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
      (RoutedNetR (ACTOutput n) (PlainACTNetR n)) :=
  fun κ z => pre κ z >>= fun rs =>
    pollNotes c₁ c₂ rs.1 rs.2 >>= onIssued (spendProbeStage c₁ c₂ ctx d right)

/-- Whether a party output is an issuer view of a pending spend with debit `d`. -/
@[expose] public def isPendingSpendOf (d : ℕ) : Option (ACTOutput n) → Bool
  | some (.pendingSpend _ _ d') => decide (d' = d)
  | _ => false

/-- Delivery stage: client `c1` spends its note with `(ctx, d)`, the schedule `post` runs, and the
stage outputs whether `post`'s final party output is a pending spend with debit `d`. -/
@[expose] public def spendDeliverStage (c₁ : Fin (n + 1)) (ctx : List Bool) (d : ℕ)
    (post : ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n))) (u₁ : ℕ) :
    ProbOracleComp (PlainACTEnvSpec n) Bool := do
  let _ ← queryParty c₁ (.spendReq u₁ ctx d)
  let o ← post
  pure (isPendingSpendOf d o)

/-- Delivery-completeness environment: run `pre`, poll both issuances, and (if both succeeded) run
`spendDeliverStage` with schedule `post kappa z`. -/
@[expose] public def spendDeliverEnv
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    (c₁ c₂ : Fin (n + 1)) (ctx : List Bool) (d : ℕ) :
    Environment (n + 1) ACTInput (ACTOutput n) (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
      (RoutedNetR (ACTOutput n) (PlainACTNetR n)) :=
  fun κ z => pre κ z >>= fun rs =>
    pollNotes c₁ c₂ rs.1 rs.2 >>= onIssued fun u₁ _ => spendDeliverStage c₁ ctx d (post κ z) u₁

/-- Issuance-prefix guard: no party input is a `spendReq`, and every `issueReq` uses context `ctx`
and an amount of at least `dmax`. Adversary queries are unrestricted. -/
@[expose] public def IssueOnlyQuery {AdvQ : Type} (ctx : List Bool) (dmax : ℕ) :
    (Fin (n + 1) × ACTInput) ⊕ AdvQ → Prop
  | .inl (_, .spendReq _ _ _) => False
  | .inl (_, .issueReq c a) => c = ctx ∧ dmax ≤ a
  | _ => True

/-- Schedule guard: never activate party `c`, neither by a party input nor by a delivery. -/
@[expose] public def AvoidsQuery (c : Fin (n + 1)) :
    (Fin (n + 1) × ACTInput) ⊕ RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n) → Prop
  | .inl (i, _) => i ≠ c
  | .inr (.inr (.deliver j _)) => j ≠ c
  | _ => True

/-- Real-world probability that `spendProbeEnv` (with `c1` spending) sees a new `c1`-sent packet. -/
@[expose] public noncomputable def emitProb (P : PlainACTProtocol n LState Msg)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ)) (c₁ c₂ : Fin (n + 1))
    (ctx : List Bool) (d κ : ℕ) (z : List Bool) : ℝ≥0 :=
  Game.succProbability
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) ∅
      (spendProbeEnv pre c₁ c₂ ctx d false) κ z).eval

/-- Real-world probability that `spendDeliverEnv` sees the issuer report `c1`'s pending spend with
debit `d`. -/
@[expose] public noncomputable def deliverProb (P : PlainACTProtocol n LState Msg)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    (c₁ c₂ : Fin (n + 1)) (ctx : List Bool) (d κ : ℕ) (z : List Bool) : ℝ≥0 :=
  Game.succProbability
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) ∅
      (spendDeliverEnv pre post c₁ c₂ ctx d) κ z).eval

end Cslib.Crypto.Protocols.UC.ACT
