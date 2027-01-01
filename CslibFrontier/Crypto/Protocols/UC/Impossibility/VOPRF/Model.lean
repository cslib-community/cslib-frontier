/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.VOPRF
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.VOPRF.Potential
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model VOPRF Protocol Class and Corrupted-Server Experiment

This module defines `PlainVOPRFProtocol` (fixed `extraRounds + 1` client-then-server message
rounds per oblivious evaluation, per-evaluation client/server state re-initialized on each
evaluation -- so parties are stateless across distinct evaluations aside from `(p, pk)` / `sk` and
the server's `allowed`/`used` ticket counters -- explicit `publishPK` delivery, direct server
evaluation `serverDirect`, and no random oracle, CRS, or trusted setup), its UC `Protocol`
embedding `PlainVOPRFProtocol.toProtocol`, the standalone honest agreement experiment
`multiEvalRun`, the corrupted-server distinguishing environments `corruptServerEnv` and
`corruptServerEnvSeq` at `C = {0}`, their call and adversary-port query budgets, and their exact
real-world execution laws.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFNetQ`,
  `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFNetR`: plain-model network port interface.
* `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFProtocol`,
  `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFState`,
  `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFState.toNetStatus`,
  `Cslib.Crypto.Protocols.UC.VOPRF.plainVOPRFOnInput`,
  `Cslib.Crypto.Protocols.UC.VOPRF.plainVOPRFOnNet`,
  `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFProtocol.toProtocol`: protocol class and embedding.
* `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFProtocol.evalRoundLoop`,
  `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFProtocol.sampleTargets`,
  `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFProtocol.multiEvalLoop`,
  `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFProtocol.multiEvalRun`,
  `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFProtocol.multiAcceptProb`,
  `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFProtocol.acceptProb`: honest agreement experiments.
* `Cslib.Crypto.Protocols.UC.VOPRF.corruptServerRoundLoop`,
  `Cslib.Crypto.Protocols.UC.VOPRF.corruptServerEvalLoop`,
  `Cslib.Crypto.Protocols.UC.VOPRF.corruptServerEnv`,
  `Cslib.Crypto.Protocols.UC.VOPRF.seqInputs`,
  `Cslib.Crypto.Protocols.UC.VOPRF.corruptServerEnvSeq`: corrupted-server environments.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFProtocol.toProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFProtocol.toProtocol_polyBounded`: protocol budgets.
* `Cslib.Crypto.Protocols.UC.VOPRF.nodup_seqInputs`,
  `Cslib.Crypto.Protocols.UC.VOPRF.sampleTargets_mem_support`,
  `Cslib.Crypto.Protocols.UC.VOPRF.advBounded_corruptServerEvalLoop`,
  `Cslib.Crypto.Protocols.UC.VOPRF.corruptServerEnv_extQueryBounded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.corruptServerEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.corruptServerEnvSeq_polyBounded`: environment budgets.
* `Cslib.Crypto.Protocols.UC.VOPRF.eval_exec_real_corruptServerEnv`,
  `Cslib.Crypto.Protocols.UC.VOPRF.succProbability_exec_real_corruptServerEnv`: real-world laws.
-/

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Polynomial
open Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Plain-model VOPRF protocol interface -/

/-- Network queries for a plain-model two-party VOPRF protocol (no ROM, CRS, or setup). -/
public inductive PlainVOPRFNetQ (Param Key MsgC MsgS : Type) : Type
  /-- Read client-visible status: `(clientPK, allowed, pending.isSome)`. -/
  | status
  /-- Deliver public parameters and server public key to honest client `1` (write-once): delivers
  the honest server's `(param, pk)` when `0 not in C`, and the adversary-supplied `(p, pk)` when
  `0 in C`. -/
  | publishPK (p : Param) (pk : Key)
  /-- Read the pending client-to-server message `(round, msg)`. -/
  | readClientMsg
  /-- Deliver a server-to-client message for round `r` to honest client `1`. -/
  | deliverServerMsg (r : ℕ) (ms : MsgS)
  /-- Read the pending server-to-client message `(round, msg)`. -/
  | readServerMsg
  /-- Deliver a client-to-server message for round `r` to honest server `0`. -/
  | deliverClientMsg (r : ℕ) (mc : MsgC)
  deriving DecidableEq, Repr

/-- Network replies for a plain-model two-party VOPRF protocol. -/
public inductive PlainVOPRFNetR (Param Key MsgC MsgS : Type) : Type
  /-- Status snapshot: `(clientPK, allowed, pending.isSome)`. -/
  | status (clientPK : Option (Param × Key)) (allowed : ℕ) (pending : Bool)
  /-- Pending client-to-server message, if any. -/
  | clientMsg (msg : Option (ℕ × MsgC))
  /-- Pending server-to-client message, if any. -/
  | serverMsg (msg : Option (ℕ × MsgS))
  /-- Whether a delivered message was accepted. -/
  | ack (ok : Bool)
  deriving DecidableEq, Repr

/-- Plain-model two-party VOPRF protocol with `extraRounds + 1` client-then-server message rounds
per oblivious evaluation and no random oracle, CRS, or trusted setup. Both client and server are
stateless across distinct evaluations (aside from `(param, pk)` / `sk` and the server's
`allowed`/`used` ticket counters): per-evaluation `ClientState` and `ServerState` are freshly
initialized on every evaluation. -/
public structure PlainVOPRFProtocol (Param Key Sk MsgC MsgS : Type) where
  /-- Server parameter and key-pair generator. -/
  keygen : ℕ → ProbComp (Param × Sk × Key)
  /-- Server direct evaluation algorithm (party `0`'s `.serverEval x`). -/
  serverDirect : ℕ → Sk → List Bool → ProbComp ℕ
  /-- Number of additional interaction rounds beyond the initial client-server round. -/
  extraRounds : ℕ
  /-- Client per-evaluation state type. -/
  ClientState : Type
  /-- Server per-evaluation state type. -/
  ServerState : Type
  /-- Initialize honest client state for input `x` under `(p, pk)`. -/
  initClient : ℕ → Param → Key → List Bool → ProbComp ClientState
  /-- Produce the client's round-`r` outgoing message. -/
  clientMsg : ℕ → ℕ → ClientState → ProbComp (MsgC × ClientState)
  /-- Process the server's round-`r` message; on the final round return `Option Nat`. -/
  clientRecv : ℕ → ℕ → MsgS → ClientState → ProbComp (Option ℕ × ClientState)
  /-- Initialize honest server state for a new evaluation session. -/
  initServer : ℕ → Sk → ProbComp ServerState
  /-- Process a client's round-`r` message and emit the server's round-`r` reply. -/
  serverMsg : ℕ → Sk → ℕ → MsgC → ServerState → ProbComp (MsgS × ServerState)

/-- Execution state of `PlainVOPRFProtocol.toProtocol`. -/
public structure PlainVOPRFState
    (Param Key Sk MsgC MsgS ClientState ServerState : Type) : Type where
  /-- Honest server public parameters. -/
  param : Param
  /-- Honest server secret key. -/
  sk : Sk
  /-- Honest server public key. -/
  pk : Key
  /-- Write-once public parameters and key delivered to honest client `1`. -/
  clientPK : Option (Param × Key) := none
  /-- Evaluations authorized by server `0`. -/
  allowed : ℕ := 0
  /-- Honest-server tickets consumed by interactive evaluations. -/
  used : ℕ := 0
  /-- Active honest-client round and state. -/
  pendingClient : Option (ℕ × ClientState) := none
  /-- Pending client-to-server message buffer. -/
  cMsg : Option (ℕ × MsgC) := none
  /-- Active honest-server round and state. -/
  pendingServer : Option (ℕ × ServerState) := none
  /-- Pending server-to-client message buffer. -/
  sMsg : Option (ℕ × MsgS) := none
  /-- Last delivered honest-client digest ready for `poll`. -/
  ready : Option ℕ := none

/-- Status summary exposed by `PlainVOPRFNetQ.status`. -/
@[expose] public def PlainVOPRFState.toNetStatus
    {Param Key Sk MsgC MsgS ClientState ServerState : Type}
    (s : PlainVOPRFState Param Key Sk MsgC MsgS ClientState ServerState) :
    PlainVOPRFNetR Param Key MsgC MsgS :=
  .status s.clientPK s.allowed s.pendingClient.isSome

/-- Party-port transition of `PlainVOPRFProtocol.toProtocol`. Honest server `0` exposes its own
`(param, pk)` on `.params`; a corrupted client (`clientCorrupt = true`) has no direct access to
`sk` or `serverDirect` and must interact with an honest server through the network port. -/
@[expose] public def plainVOPRFOnInput {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (clientCorrupt : Bool)
    (i : Fin 2) (x : VOPRFInput)
    (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) :
    ProbComp (Option (VOPRFOutput Param Key) ×
      PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) :=
  if i = 0 then
    match x with
    | .params => pure (some (.params s.param s.pk), s)
    | .allow => pure (none, { s with allowed := s.allowed + 1 })
    | .serverEval inp => do
      let y ← P.serverDirect κ s.sk inp
      return (some (.value y), s)
    | .eval _ | .poll => pure (none, s)
  else
    match x with
    | .params => pure (s.clientPK.map fun (p, pk) => .params p pk, s)
    | .eval inp =>
      if clientCorrupt then
        pure (none, s)
      else
        match s.pendingClient, s.clientPK with
        | none, some (p, pk) => do
          let cs0 ← P.initClient κ p pk inp
          let (mc, cs1) ← P.clientMsg κ 0 cs0
          return (none, {
            s with pendingClient := some (0, cs1), cMsg := some (0, mc), ready := none
          })
        | _, _ => pure (none, s)
    | .poll => pure (s.ready.map .value, s)
    | .serverEval _ | .allow => pure (none, s)

/-- Network-port transition of `PlainVOPRFProtocol.toProtocol`. When `serverCorrupt = false`,
`.publishPK` delivers the honest server's `(s.param, s.pk)` rather than adversary-chosen keys;
when `serverCorrupt = true`, it delivers the adversary-supplied `(p, pk)`. -/
@[expose] public def plainVOPRFOnNet {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (serverCorrupt : Bool)
    (q : PlainVOPRFNetQ Param Key MsgC MsgS)
    (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) :
    ProbComp (PlainVOPRFNetR Param Key MsgC MsgS ×
      PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) :=
  match q with
  | .status => pure (s.toNetStatus, s)
  | .publishPK p pk =>
    if s.clientPK.isNone then
      let published := if serverCorrupt then (p, pk) else (s.param, s.pk)
      let s' := { s with clientPK := some published }
      pure (s'.toNetStatus, s')
    else pure (s.toNetStatus, s)
  | .readClientMsg => pure (.clientMsg s.cMsg, s)
  | .deliverServerMsg r ms =>
    match s.pendingClient with
    | some (rCur, cs) =>
      if rCur = r then do
        let (out?, cs1) ← P.clientRecv κ r ms cs
        if r + 1 < P.extraRounds + 1 then do
          let (mc, cs2) ← P.clientMsg κ (r + 1) cs1
          return (.ack true, {
            s with pendingClient := some (r + 1, cs2), cMsg := some (r + 1, mc)
          })
        else
          return (.ack true, {
            s with pendingClient := none, cMsg := none, ready := out?
          })
      else pure (.ack false, s)
    | none => pure (.ack false, s)
  | .readServerMsg => pure (.serverMsg s.sMsg, s)
  | .deliverClientMsg r mc =>
    if !serverCorrupt then
      match s.pendingServer with
      | none =>
        if r = 0 ∧ s.used < s.allowed then do
          let ss0 ← P.initServer κ s.sk
          let (ms, ss1) ← P.serverMsg κ s.sk 0 mc ss0
          let active := if 1 < P.extraRounds + 1 then some (1, ss1) else none
          return (.ack true, {
            s with used := s.used + 1, pendingServer := active, sMsg := some (0, ms)
          })
        else pure (.ack false, s)
      | some (rCur, ss) =>
        if rCur = r then do
          let (ms, ss1) ← P.serverMsg κ s.sk r mc ss
          let active := if r + 1 < P.extraRounds + 1 then some (r + 1, ss1) else none
          return (.ack true, { s with pendingServer := active, sMsg := some (r, ms) })
        else pure (.ack false, s)
    else pure (.ack false, s)

/-- Embed a plain-model VOPRF protocol into UC `Protocol`. -/
@[expose] public def PlainVOPRFProtocol.toProtocol {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) :
    Protocol 2 VOPRFInput (VOPRFOutput Param Key)
      (PlainVOPRFNetQ Param Key MsgC MsgS) (PlainVOPRFNetR Param Key MsgC MsgS) :=
  fun κ C =>
    { State := PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState
      init := do
        let (p, sk, pk) ← P.keygen κ
        return { param := p, sk := sk, pk := pk }
      handle := fun q =>
        match q with
        | .inl (i, x) =>
          StateT.mk fun s =>
            ProbOracleComp.sample (plainVOPRFOnInput P κ (decide ((1 : Fin 2) ∈ C)) i x s)
        | .inr qn =>
          StateT.mk fun s =>
            ProbOracleComp.sample (plainVOPRFOnNet P κ (decide ((0 : Fin 2) ∈ C)) qn s) }

/-! ### Protocol call budgets -/

private theorem plainVOPRFOnInput_isQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    {bE bIC bCM : ℕ} (κ : ℕ) (clientCorrupt : Bool) (i : Fin 2) (x : VOPRFInput)
    (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState)
    (hE : ∀ sk inp, (P.serverDirect κ sk inp).IsQueryBounded bE)
    (hIC : ∀ p pk inp, (P.initClient κ p pk inp).IsQueryBounded bIC)
    (hCM : ∀ r cs, (P.clientMsg κ r cs).IsQueryBounded bCM) :
    (plainVOPRFOnInput P κ clientCorrupt i x s).IsQueryBounded (max bE (bIC + bCM)) := by
  by_cases hi : i = 0 <;> simp only [plainVOPRFOnInput, hi, ↓reduceIte] <;> cases x <;>
    try exact .pure _ _
  · exact (hE _ _).bind_pure.mono (le_max_left _ _)
  · cases clientCorrupt <;> try exact .pure _ _
    cases s.pendingClient <;> try exact .pure _ _
    cases s.clientPK <;> try exact .pure _ _
    exact ((hIC _ _ _).bind fun _ => (hCM _ _).bind_pure).mono (le_max_right _ _)

private theorem plainVOPRFOnNet_isQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    {bCM bCR bIS bSM : ℕ} (κ : ℕ) (serverCorrupt : Bool)
    (q : PlainVOPRFNetQ Param Key MsgC MsgS)
    (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState)
    (hCM : ∀ r cs, (P.clientMsg κ r cs).IsQueryBounded bCM)
    (hCR : ∀ r ms cs, (P.clientRecv κ r ms cs).IsQueryBounded bCR)
    (hIS : ∀ sk, (P.initServer κ sk).IsQueryBounded bIS)
    (hSM : ∀ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded bSM) :
    (plainVOPRFOnNet P κ serverCorrupt q s).IsQueryBounded (max (bCR + bCM) (bIS + bSM)) := by
  cases q with
  | status | readClientMsg | readServerMsg => exact .pure _ _
  | publishPK _ _ => dsimp only [plainVOPRFOnNet]; split_ifs <;> exact .pure _ _
  | deliverServerMsg r ms =>
    dsimp only [plainVOPRFOnNet]
    cases s.pendingClient with
    | none => exact .pure _ _
    | some pCur =>
      rcases pCur with ⟨rCur, cs⟩
      dsimp only
      by_cases hr : rCur = r
      · rw [ite_eq_left hr]
        refine ((hCR r ms cs).bind fun _ => ?_).mono (le_max_left _ _)
        split_ifs
        · exact (hCM _ _).bind_pure
        · exact .pure _ _
      · rw [ite_eq_right hr]; exact .pure _ _
  | deliverClientMsg r mc =>
    dsimp only [plainVOPRFOnNet]
    cases serverCorrupt with
    | true => exact .pure _ _
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      cases s.pendingServer with
      | none =>
        dsimp only
        by_cases h0 : r = 0 ∧ s.used < s.allowed
        · rw [ite_eq_left h0]
          exact ((hIS _).bind fun _ => (hSM _ _ _ _).bind_pure).mono (le_max_right _ _)
        · rw [ite_eq_right h0]; exact .pure _ _
      | some pCur =>
        rcases pCur with ⟨rCur, ss⟩
        dsimp only
        by_cases hr : rCur = r
        · rw [ite_eq_left hr]
          exact (hSM _ _ _ _).bind_pure.mono (le_trans (Nat.le_add_left _ _) (le_max_right _ _))
        · rw [ite_eq_right hr]; exact .pure _ _

/-- Per-activation call bound for `PlainVOPRFProtocol.toProtocol` at security parameter `kappa`. -/
public theorem PlainVOPRFProtocol.toProtocol_isBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    {bK bE bIC bCM bCR bIS bSM : ℕ} (κ : ℕ) (C : Finset (Fin 2))
    (hK : (P.keygen κ).IsQueryBounded bK)
    (hE : ∀ sk x, (P.serverDirect κ sk x).IsQueryBounded bE)
    (hIC : ∀ p pk x, (P.initClient κ p pk x).IsQueryBounded bIC)
    (hCM : ∀ r cs, (P.clientMsg κ r cs).IsQueryBounded bCM)
    (hCR : ∀ r ms cs, (P.clientRecv κ r ms cs).IsQueryBounded bCR)
    (hIS : ∀ sk, (P.initServer κ sk).IsQueryBounded bIS)
    (hSM : ∀ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded bSM) :
    (P.toProtocol κ C).IsBounded
      (max bK (max (max bE (bIC + bCM)) (max (bCR + bCM) (bIS + bSM)))) := by
  refine ⟨hK.bind_pure.mono (le_max_left _ _), fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | qn
  · exact (Machine.isQueryBounded_sample
      (plainVOPRFOnInput_isQueryBounded P κ _ i x s hE hIC hCM)).mono
        (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (Machine.isQueryBounded_sample
      (plainVOPRFOnNet_isQueryBounded P κ _ qn s hCM hCR hIS hSM)).mono
        (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Polynomial call bound for `PlainVOPRFProtocol.toProtocol` when every subroutine admits a
polynomial call bound in the security parameter `kappa`. -/
public theorem PlainVOPRFProtocol.toProtocol_polyBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    {pK pE pIC pCM pCR pIS pSM : Polynomial ℕ}
    (hK : ∀ κ, (P.keygen κ).IsQueryBounded (pK.eval κ))
    (hE : ∀ κ sk x, (P.serverDirect κ sk x).IsQueryBounded (pE.eval κ))
    (hIC : ∀ κ p pk x, (P.initClient κ p pk x).IsQueryBounded (pIC.eval κ))
    (hCM : ∀ κ r cs, (P.clientMsg κ r cs).IsQueryBounded (pCM.eval κ))
    (hCR : ∀ κ r ms cs, (P.clientRecv κ r ms cs).IsQueryBounded (pCR.eval κ))
    (hIS : ∀ κ sk, (P.initServer κ sk).IsQueryBounded (pIS.eval κ))
    (hSM : ∀ κ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded (pSM.eval κ)) :
    P.toProtocol.PolyBounded (pK + pE + pIC + pCM + pCR + pIS + pSM) := by
  intro κ C
  refine (P.toProtocol_isBounded κ C (hK κ) (hE κ) (hIC κ) (hCM κ) (hCR κ) (hIS κ) (hSM κ)).mono ?_
  simp only [Polynomial.eval_add]
  omega

/-! ### Honest agreement experiment and corrupted-server environment -/

/-- Run `rem` consecutive client-server rounds starting at round `r` with outgoing message `mc`. -/
@[expose] public def PlainVOPRFProtocol.evalRoundLoop {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (κ : ℕ) (sk : Sk) :
    ℕ → ℕ → MsgC → P.ClientState → P.ServerState → ProbComp (Option ℕ)
  | 0, _, _, _, _ => pure none
  | 1, r, mc, cs, ss => do
    let (ms, _) ← P.serverMsg κ sk r mc ss
    let (out?, _) ← P.clientRecv κ r ms cs
    return out?
  | rem + 2, r, mc, cs, ss => do
    let (ms, ss') ← P.serverMsg κ sk r mc ss
    let (out?, cs1) ← P.clientRecv κ r ms cs
    if r + 1 < P.extraRounds + 1 then do
      let (mc', cs2) ← P.clientMsg κ (r + 1) cs1
      P.evalRoundLoop κ sk (rem + 1) (r + 1) mc' cs2 ss'
    else
      return out?

/-- Sample target digests `y_i <- P.serverDirect kappa sk x_i` for every input in `inputs`. -/
@[expose] public def PlainVOPRFProtocol.sampleTargets {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (κ : ℕ) (sk : Sk) : List (List Bool) → ProbComp (List (List Bool × ℕ))
  | [] => pure []
  | x :: xs => do
    let y ← P.serverDirect κ sk x
    let rest ← P.sampleTargets κ sk xs
    return (x, y) :: rest

/-- Sequentially run honest interactive evaluations against pre-sampled `(x, y)` targets and
return `true` iff every evaluation returns `some y`. -/
@[expose] public def PlainVOPRFProtocol.multiEvalLoop {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (κ : ℕ) (p : Param) (sk : Sk) (pk : Key) : List (List Bool × ℕ) → ProbComp Bool
  | [] => pure true
  | (x, y) :: rest => do
    let cs0 ← P.initClient κ p pk x
    let (mc, cs1) ← P.clientMsg κ 0 cs0
    let ss0 ← P.initServer κ sk
    let out? ← P.evalRoundLoop κ sk (P.extraRounds + 1) 0 mc cs1 ss0
    if out? = some y then
      P.multiEvalLoop κ p sk pk rest
    else
      pure false

/-- Standalone honest multi-input agreement experiment: sample `(p, sk, pk)` and target digests
for `inputs`, run honest interactive evaluations, and check exact agreement on every input. -/
@[expose] public def PlainVOPRFProtocol.multiEvalRun {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (κ : ℕ) (inputs : List (List Bool)) : ProbComp Bool := do
  let (p, sk, pk) ← P.keygen κ
  let targets ← P.sampleTargets κ sk inputs
  P.multiEvalLoop κ p sk pk targets

/-- Multi-input agreement probability of `P` on `inputs` at security parameter `kappa`. -/
@[expose] public noncomputable def PlainVOPRFProtocol.multiAcceptProb
    {Param Key Sk MsgC MsgS : Type} (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (κ : ℕ) (inputs : List (List Bool)) : ℝ≥0 :=
  Game.succProbability (P.multiEvalRun κ inputs).eval

/-- Single-input agreement probability of `P` on `x` at security parameter `kappa`. -/
@[expose] public noncomputable def PlainVOPRFProtocol.acceptProb {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (κ : ℕ) (x : List Bool) : ℝ≥0 :=
  P.multiAcceptProb κ [x]

/-- Drive `rem` client-server message rounds against the network port in `corruptServerEnv`. -/
@[expose] public def corruptServerRoundLoop {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (sk : Sk) :
    ℕ → P.ServerState →
      ProbOracleComp
        (execSpec 2 VOPRFInput (VOPRFOutput Param Key)
          (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
          (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
        Bool
  | 0, _ => pure true
  | rem + 1, ss => do
    let rMsg ← queryAdv (.inr .readClientMsg)
    match rMsg with
    | .inr (.clientMsg (some (r, mc))) => do
      let (ms, ss') ← ProbOracleComp.sample (P.serverMsg κ sk r mc ss)
      let _ ← queryAdv (.inr (.deliverServerMsg r ms))
      corruptServerRoundLoop P κ sk rem ss'
    | _ => pure false

/-- Evaluate each `(x, y)` target sequentially via honest client `1` and check exact agreement. -/
@[expose] public def corruptServerEvalLoop {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (sk : Sk) :
    List (List Bool × ℕ) →
      ProbOracleComp
        (execSpec 2 VOPRFInput (VOPRFOutput Param Key)
          (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
          (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
        Bool
  | [] => pure true
  | (x, y) :: rest => do
    let _ ← queryParty 1 (.eval x)
    let ss0 ← ProbOracleComp.sample (P.initServer κ sk)
    let ok ← corruptServerRoundLoop P κ sk (P.extraRounds + 1) ss0
    if ok then
      let out? ← queryParty 1 .poll
      match out? with
      | some (.value v) =>
        if v = y then
          corruptServerEvalLoop P κ sk rest
        else
          pure false
      | _ => pure false
    else
      pure false

/-- Corrupted-server distinguishing environment for `C = {0}`: samples `(p, sk, pk)` and target
digests for `inputs`, publishes `(p, pk)`, runs honest-server rounds against honest client `1`, and
returns `true` iff every client output matches its pre-sampled `serverDirect` digest. -/
@[expose] public def corruptServerEnv {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (inputs : List (List Bool)) :
    Environment 2 VOPRFInput (VOPRFOutput Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)) :=
  fun κ _ => do
    let (p, sk, pk) ← ProbOracleComp.sample (P.keygen κ)
    let targets ← ProbOracleComp.sample (P.sampleTargets κ sk inputs)
    let _ ← queryAdv (.inr (.publishPK p pk))
    corruptServerEvalLoop P κ sk targets

/-- Canonical list of `n` distinct bitstring inputs of lengths `0, 1, ..., n - 1`. -/
@[expose] public def seqInputs (n : ℕ) : List (List Bool) :=
  (List.range n).map fun i => List.replicate i true

/-- `seqInputs n` has length `n`. -/
@[simp] public theorem length_seqInputs (n : ℕ) : (seqInputs n).length = n := by
  simp [seqInputs]

/-- `seqInputs n` consists of pairwise distinct inputs. -/
public theorem nodup_seqInputs (n : ℕ) : (seqInputs n).Nodup :=
  List.nodup_range.map fun _ _ h => by simpa using congrArg List.length h

/-- Environment family running `corruptServerEnv P (seqInputs (kappa + 1))` at `kappa`. -/
@[expose] public def corruptServerEnvSeq {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) :
    Environment 2 VOPRFInput (VOPRFOutput Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)) :=
  fun κ z => corruptServerEnv P (seqInputs (κ + 1)) κ z

/-! ### Environment query budgets -/

private theorem sampleTargets_isQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) {bE : ℕ} (κ : ℕ) (sk : Sk)
    (hE : ∀ inp, (P.serverDirect κ sk inp).IsQueryBounded bE) :
    ∀ inputs, (P.sampleTargets κ sk inputs).IsQueryBounded (inputs.length * bE)
  | [] => by
    simp only [PlainVOPRFProtocol.sampleTargets, List.length_nil, zero_mul]
    exact .pure _ _
  | x :: xs => by
    have ih := sampleTargets_isQueryBounded P κ sk hE xs
    exact ((hE x).bind fun _ => ih.bind_pure).mono (by simp [Nat.succ_mul, Nat.add_comm])

/-- Every target list sampled by `sampleTargets` has `inputs` as its first projection. -/
public theorem sampleTargets_mem_support {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (sk : Sk) :
    ∀ {inputs : List (List Bool)} {targets : List (List Bool × ℕ)},
      targets ∈ (P.sampleTargets κ sk inputs).eval.support →
      targets.map Prod.fst = inputs
  | [], _, h => by
    simp only [PlainVOPRFProtocol.sampleTargets, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at h
    subst h
    rfl
  | _ :: _, _, h => by
    simp only [PlainVOPRFProtocol.sampleTargets] at h
    supp_cases h with ⟨_, _, _, hrest, rfl⟩
    simp [sampleTargets_mem_support P κ sk hrest]

private theorem corruptServerRoundLoop_extQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (sk : Sk) :
    ∀ rem ss, ProbOracleComp.IsQueryBounded (corruptServerRoundLoop P κ sk rem ss) (2 * rem)
  | 0, _ => by simp only [corruptServerRoundLoop, mul_zero]; exact .pure _ _
  | rem + 1, ss => by
    dsimp only [corruptServerRoundLoop]
    refine ((ProbOracleComp.IsQueryBounded.query _).bind fun rMsg => ?_).mono
      (show 1 + (1 + 2 * rem) ≤ 2 * (rem + 1) by omega)
    rcases rMsg with _ | (_ | _ | _ | _) <;> try exact .pure _ _
    rename_i opt
    rcases opt with _ | _ <;> try exact .pure _ _
    refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun _ => ?_).mono
      (show 0 + (1 + 2 * rem) ≤ 1 + 2 * rem by omega)
    exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      corruptServerRoundLoop_extQueryBounded P κ sk rem _

private theorem corruptServerEvalLoop_extQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (sk : Sk) :
    ∀ targets, ProbOracleComp.IsQueryBounded (corruptServerEvalLoop P κ sk targets)
      (2 * targets.length * (P.extraRounds + 2))
  | [] => by simp only [corruptServerEvalLoop, List.length_nil, mul_zero, zero_mul]; exact .pure _ _
  | (_, y) :: rest => by
    dsimp only [corruptServerEvalLoop]
    have hstep : 1 + (0 + (2 * (P.extraRounds + 1) +
        (1 + 2 * rest.length * (P.extraRounds + 2)))) ≤
        2 * ((rest.length + 1) * (P.extraRounds + 2)) := by
      ring_nf; omega
    refine ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_).mono
      (by simpa only [List.length_cons, mul_assoc] using hstep)
    refine (ProbOracleComp.IsQueryBounded.sample _).bind fun ss0 => ?_
    refine (corruptServerRoundLoop_extQueryBounded P κ sk (P.extraRounds + 1) ss0).bind
      fun ok => ?_
    cases ok <;> try exact .pure _ _
    refine (ProbOracleComp.IsQueryBounded.query _).bind fun out? => ?_
    rcases out? with _ | (_ | v) <;> try exact .pure _ _
    by_cases hv : v = y
    · simp only [hv, ↓reduceIte]
      simpa only [mul_assoc] using corruptServerEvalLoop_extQueryBounded P κ sk rest
    · simp only [hv, ↓reduceIte]; exact .pure _ _

/-- Exact external-query budget of `corruptServerEnv` (independent of private coin draws). -/
public theorem corruptServerEnv_extQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (inputs : List (List Bool))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptServerEnv P inputs κ z)
      (1 + 2 * inputs.length * (P.extraRounds + 2)) := by
  dsimp only [corruptServerEnv]
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun pkTup => ?_).mono
    (show 0 + (1 + 2 * inputs.length * (P.extraRounds + 2)) ≤ _ by omega)
  refine ProbOracleComp.isQueryBounded_sample_bind_on_support fun targets htargets => ?_
  have hlen : targets.length = inputs.length := by
    simpa using congrArg List.length (sampleTargets_mem_support P κ pkTup.2.1 htargets)
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_
  simpa only [hlen] using corruptServerEvalLoop_extQueryBounded P κ pkTup.2.1 targets

private theorem corruptServerRoundLoop_isQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) {bSM : ℕ} (κ : ℕ) (sk : Sk)
    (hSM : ∀ r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded bSM) :
    ∀ rem ss, OracleComp.IsQueryBounded (corruptServerRoundLoop P κ sk rem ss) (rem * (bSM + 2))
  | 0, _ => by simp only [corruptServerRoundLoop, zero_mul]; exact .pure _ _
  | rem + 1, ss => by
    dsimp only [corruptServerRoundLoop]
    refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun rMsg => ?_).mono
      (show 1 + (bSM + (1 + rem * (bSM + 2))) ≤ (rem + 1) * (bSM + 2) by
        simp only [Nat.succ_mul]; omega)
    rcases rMsg with _ | (_ | _ | _ | _) <;> try exact .pure _ _
    rename_i opt
    rcases opt with _ | ⟨r, mc⟩ <;> try exact .pure _ _
    refine (Machine.isQueryBounded_sample (hSM r mc ss)).bind fun pOut => ?_
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      corruptServerRoundLoop_isQueryBounded P κ sk hSM rem pOut.2

private theorem corruptServerEvalLoop_isQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) {bIS bSM : ℕ} (κ : ℕ) (sk : Sk)
    (hIS : (P.initServer κ sk).IsQueryBounded bIS)
    (hSM : ∀ r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded bSM) :
    ∀ targets, OracleComp.IsQueryBounded (corruptServerEvalLoop P κ sk targets)
      (targets.length * (bIS + (P.extraRounds + 1) * (bSM + 2) + 2))
  | [] => by simp only [corruptServerEvalLoop, List.length_nil, zero_mul]; exact .pure _ _
  | (_, y) :: rest => by
    dsimp only [corruptServerEvalLoop]
    have hstep : 1 + (bIS + ((P.extraRounds + 1) * (bSM + 2) +
        (1 + rest.length * (bIS + (P.extraRounds + 1) * (bSM + 2) + 2)))) ≤
        (rest.length + 1) * (bIS + (P.extraRounds + 1) * (bSM + 2) + 2) := by
      simp only [Nat.succ_mul]; omega
    refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => ?_).mono hstep
    refine (Machine.isQueryBounded_sample hIS).bind fun ss0 => ?_
    refine (corruptServerRoundLoop_isQueryBounded P κ sk hSM (P.extraRounds + 1) ss0).bind
      fun ok => ?_
    cases ok <;> try exact .pure _ _
    refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun out? => ?_
    rcases out? with _ | (_ | v) <;> try exact .pure _ _
    by_cases hv : v = y
    · simp only [hv, ↓reduceIte]
      exact corruptServerEvalLoop_isQueryBounded P κ sk hIS hSM rest
    · simp only [hv, ↓reduceIte]; exact .pure _ _

/-- Total oracle- and sample-call budget of `corruptServerEnv P inputs kappa z`. -/
public theorem corruptServerEnv_isQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) {bK bE bIS bSM : ℕ}
    (inputs : List (List Bool)) (κ : ℕ) (z : List Bool)
    (hK : (P.keygen κ).IsQueryBounded bK)
    (hE : ∀ sk inp, (P.serverDirect κ sk inp).IsQueryBounded bE)
    (hIS : ∀ sk, (P.initServer κ sk).IsQueryBounded bIS)
    (hSM : ∀ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded bSM) :
    OracleComp.IsQueryBounded (corruptServerEnv P inputs κ z)
      (bK + inputs.length * (bE + bIS + (P.extraRounds + 1) * (bSM + 2) + 2) + 1) := by
  dsimp only [corruptServerEnv]
  have hstep : bK + (inputs.length * bE +
      (1 + inputs.length * (bIS + (P.extraRounds + 1) * (bSM + 2) + 2))) ≤
      bK + inputs.length * (bE + bIS + (P.extraRounds + 1) * (bSM + 2) + 2) + 1 := by
    ring_nf; omega
  refine OracleComp.IsCostBounded.mono ?_ hstep
  refine (Machine.isQueryBounded_sample hK).bind fun pkTup => ?_
  refine (Machine.isQueryBounded_sample
      (sampleTargets_isQueryBounded P κ pkTup.2.1 (hE _) inputs)).bind_on_support
    fun targets htargets => ?_
  rw [ProbOracleComp.support_sample] at htargets
  have hlen : targets.length = inputs.length := by
    simpa using congrArg List.length (sampleTargets_mem_support P κ pkTup.2.1 htargets)
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => ?_
  simpa only [hlen] using
    corruptServerEvalLoop_isQueryBounded P κ pkTup.2.1 (hIS _) (hSM _) targets

/-- Polynomial call budget for `corruptServerEnvSeq P`. -/
public theorem corruptServerEnvSeq_polyBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    {pK pE pIS pSM : Polynomial ℕ}
    (hK : ∀ κ, (P.keygen κ).IsQueryBounded (pK.eval κ))
    (hE : ∀ κ sk inp, (P.serverDirect κ sk inp).IsQueryBounded (pE.eval κ))
    (hIS : ∀ κ sk, (P.initServer κ sk).IsQueryBounded (pIS.eval κ))
    (hSM : ∀ κ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded (pSM.eval κ)) :
    (corruptServerEnvSeq P).PolyBounded
      (pK + (X + 1) * (pE + pIS + C (P.extraRounds + 1) * (pSM + C 2) + C 2) + C 1) := by
  intro κ z
  have h := corruptServerEnv_isQueryBounded P (seqInputs (κ + 1)) κ z
    (hK κ) (hE κ) (hIS κ) (hSM κ)
  rw [length_seqInputs] at h
  refine h.mono ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one]
  exact le_rfl

private theorem advBounded_roundLoop {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (sk : Sk) :
    ∀ rem ss, AdvBounded (2 * rem) (corruptServerRoundLoop P κ sk rem ss)
  | 0, _ => by simp only [corruptServerRoundLoop, mul_zero]; exact .pure _ _
  | rem + 1, ss => by
    dsimp only [corruptServerRoundLoop]
    refine ((ProbOracleComp.isCostBounded_query
        (Sum.elim (fun _ => 0) (fun _ => 1)) (.inr _)).bind fun rMsg => ?_).mono
      (show 1 + (1 + 2 * rem) ≤ 2 * (rem + 1) by omega)
    rcases rMsg with _ | (_ | _ | _ | _) <;> try exact .pure _ _
    rename_i opt
    rcases opt with _ | _ <;> try exact .pure _ _
    refine ((ProbOracleComp.isCostBounded_sample
        (Sum.elim (fun _ => 0) (fun _ => 1)) _).bind fun ⟨_, ss'⟩ => ?_).mono
      (show 0 + (1 + 2 * rem) ≤ 1 + 2 * rem by omega)
    exact (ProbOracleComp.isCostBounded_query
        (Sum.elim (fun _ => 0) (fun _ => 1)) (.inr _)).bind fun _ =>
      advBounded_roundLoop P κ sk rem ss'

/-- Adversary-port query budget for `corruptServerEvalLoop`. -/
public theorem advBounded_corruptServerEvalLoop {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (sk : Sk) :
    ∀ targets, AdvBounded (2 * targets.length * (P.extraRounds + 1))
      (corruptServerEvalLoop P κ sk targets)
  | [] => by
    simp only [corruptServerEvalLoop, List.length_nil, mul_zero, zero_mul]
    exact .pure _ _
  | (x, y) :: rest => by
    dsimp only [corruptServerEvalLoop]
    refine ((ProbOracleComp.isCostBounded_query
        (Sum.elim (fun _ => 0) (fun _ => 1))
        (.inl (1, VOPRFInput.eval x))).bind fun _ => ?_).mono
      (show 0 + (0 + (2 * (P.extraRounds + 1) +
          (0 + 2 * rest.length * (P.extraRounds + 1)))) ≤
          2 * (rest.length + 1) * (P.extraRounds + 1) by ring_nf; omega)
    refine (ProbOracleComp.isCostBounded_sample _ _).bind fun ss0 => ?_
    refine (advBounded_roundLoop P κ sk (P.extraRounds + 1) ss0).bind fun ok => ?_
    cases ok <;> try exact .pure _ _
    refine (ProbOracleComp.isCostBounded_query
        (Sum.elim (fun _ => 0) (fun _ => 1))
        (.inl (1, VOPRFInput.poll))).bind fun out? => ?_
    rcases out? with _ | (_ | v) <;> try exact .pure _ _
    by_cases hv : v = y
    · simp only [hv, ↓reduceIte]
      exact advBounded_corruptServerEvalLoop P κ sk rest
    · simp only [hv, ↓reduceIte]; exact .pure _ _

/-! ### Exact real-world execution laws -/

private theorem closeEval_corruptRouter_real_party1 {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (x : VOPRFInput)
    (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) :
    Machine.closeEval ((corruptRouter {0} (P.toProtocol κ {0})).runFrom (queryParty 1 x) s) =
      (plainVOPRFOnInput P κ false 1 x s).eval := by
  let M := corruptRouter ({0} : Finset (Fin 2)) (P.toProtocol κ ({0} : Finset (Fin 2)))
  let st : M.State := s
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  change Machine.closeEval (M.runFrom (queryParty 1 x) st) = _
  rw [queryParty, Machine.runFrom_query, closeEval_corruptRouter_inl {0} (P.toProtocol κ {0}) 1 x s,
    ite_eq_right h1]
  simp only [PlainVOPRFProtocol.toProtocol, StateT.run, StateT.mk, decide_eq_false_iff_not.mpr h1,
    Machine.closeEval_sample]
  rfl

private theorem closeEval_corruptRouter_real_net {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ)
    (q : PlainVOPRFNetQ Param Key MsgC MsgS)
    (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) :
    Machine.closeEval ((corruptRouter {0} (P.toProtocol κ {0})).runFrom (queryAdv (.inr q)) s) =
      (plainVOPRFOnNet P κ true q s).eval.map fun (r, s') => (.inr r, s') := by
  let M := corruptRouter ({0} : Finset (Fin 2)) (P.toProtocol κ ({0} : Finset (Fin 2)))
  let st : M.State := s
  change Machine.closeEval (M.runFrom (queryAdv (.inr q)) st) = _
  rw [queryAdv, Machine.runFrom_query, closeEval_corruptRouter_inr_inr {0} (P.toProtocol κ {0}) q s]
  simp only [PlainVOPRFProtocol.toProtocol, StateT.run, StateT.mk,
    decide_eq_true (Finset.mem_singleton_self (0 : Fin 2)), Machine.closeEval_sample]
  rfl

private theorem closeEval_real_roundLoop {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (sk : Sk) :
    ∀ (rem r : ℕ) (mc : MsgC) (cs : P.ClientState) (ss : P.ServerState)
      (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState),
      s.pendingClient = some (r, cs) → s.cMsg = some (r, mc) →
      r + rem = P.extraRounds + 1 → 0 < rem →
      Machine.closeEval
        ((corruptRouter {0} (P.toProtocol κ {0})).runFrom
          (corruptServerRoundLoop P κ sk rem ss) s) =
        (P.evalRoundLoop κ sk rem r mc cs ss).eval.map fun out? =>
          (true, { s with pendingClient := none, cMsg := none, ready := out? })
  | 0, _, _, _, _, _, _, _, _, hpos => absurd hpos (Nat.not_lt_zero 0)
  | rem + 1, r, mc, cs, ss, s, hpend, hcmsg, hsum, _ => by
    let M := corruptRouter ({0} : Finset (Fin 2)) (P.toProtocol κ ({0} : Finset (Fin 2)))
    let st : M.State := s
    change Machine.closeEval (M.runFrom (corruptServerRoundLoop P κ sk (rem + 1) ss) st) = _
    dsimp only [corruptServerRoundLoop]
    rw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_corruptRouter_real_net]
    simp only [plainVOPRFOnNet, hcmsg, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    change Machine.closeEval (M.runFrom (ProbOracleComp.sample (P.serverMsg κ sk r mc ss) >>=
      fun p => queryAdv (.inr (.deliverServerMsg r p.1)) >>=
        fun _ => corruptServerRoundLoop P κ sk rem p.2) st) = _
    rw [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_sample,
      Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map]
    cases rem with
    | zero =>
      have hnot : ¬ (r + 1 < P.extraRounds + 1) := by omega
      simp only [PlainVOPRFProtocol.evalRoundLoop, ProbComp.eval_bind, PMF.map_bind]
      congr 1; funext ⟨ms, ss'⟩
      simp only [Function.comp_def]
      rw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_corruptRouter_real_net]
      simp only [plainVOPRFOnNet, hpend, ↓reduceIte, hnot, ProbComp.eval_bind, PMF.map_bind,
        PMF.bind_bind, corruptServerRoundLoop, Machine.runFrom_pure, Machine.closeEval_pure,
        ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
    | succ rem' =>
      have hlt : r + 1 < P.extraRounds + 1 := by omega
      simp only [PlainVOPRFProtocol.evalRoundLoop, ProbComp.eval_bind, PMF.map_bind]
      congr 1; funext ⟨ms, ss'⟩
      simp only [Function.comp_def]
      rw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_corruptRouter_real_net]
      simp only [plainVOPRFOnNet, hpend, ↓reduceIte, hlt, ProbComp.eval_bind, PMF.map_bind,
        PMF.bind_bind, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
      congr 1; funext ⟨_, cs1⟩; congr 1; funext ⟨mc', cs2⟩
      exact closeEval_real_roundLoop P κ sk (rem' + 1) (r + 1) mc' cs2 ss'
        { s with pendingClient := some (r + 1, cs2), cMsg := some (r + 1, mc') }
        rfl rfl (by omega) (Nat.succ_pos _)

private theorem closeEval_real_evalLoop {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (p : Param) (sk : Sk) (pk : Key) :
    ∀ (targets : List (List Bool × ℕ))
      (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState),
      s.clientPK = some (p, pk) → s.pendingClient = none →
      (Machine.closeEval
        ((corruptRouter {0} (P.toProtocol κ {0})).runFrom
          (corruptServerEvalLoop P κ sk targets) s)).map Prod.fst =
        (P.multiEvalLoop κ p sk pk targets).eval
  | [], s, _, _ => by
    uc_norm [corruptServerEvalLoop, PlainVOPRFProtocol.multiEvalLoop]
  | (x, y) :: rest, s, hpk, hpend => by
    let M := corruptRouter ({0} : Finset (Fin 2)) (P.toProtocol κ ({0} : Finset (Fin 2)))
    let st : M.State := s
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    change (Machine.closeEval
      (M.runFrom (corruptServerEvalLoop P κ sk ((x, y) :: rest)) st)).map Prod.fst = _
    dsimp only [corruptServerEvalLoop, PlainVOPRFProtocol.multiEvalLoop]
    rw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_corruptRouter_real_party1]
    simp only [plainVOPRFOnInput, h10, ↓reduceIte, Bool.false_eq_true, hpend, hpk,
      ProbComp.eval_bind, ProbComp.eval_pure]
    change PMF.map Prod.fst (((P.initClient κ p pk x).eval.bind fun cs0 =>
      (P.clientMsg κ 0 cs0).eval.bind fun ⟨mc, cs1⟩ =>
        PMF.pure ((none : Option (VOPRFOutput Param Key)), ({
          s with
          clientPK := some (p, pk), pendingClient := some (0, cs1),
          cMsg := some (0, mc), ready := none
        } : M.State))).bind fun a => _) = _
    simp only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
    refine congrArg _ (funext fun cs0 => congrArg _ (funext fun ⟨mc, cs1⟩ => ?_))
    let st1 : M.State := {
      s with
      clientPK := some (p, pk), pendingClient := some (0, cs1), cMsg := some (0, mc), ready := none
    }
    change (Machine.closeEval (M.runFrom _ st1)).map Prod.fst = _
    rw [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_sample,
      Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun ss0 => ?_)
    simp only [Function.comp_def]
    rw [Machine.runFrom_bind, Machine.closeEval_bind,
      show Machine.closeEval (M.runFrom (corruptServerRoundLoop P κ sk (P.extraRounds + 1) ss0) st1)
        = _ from closeEval_real_roundLoop P κ sk (P.extraRounds + 1) 0 mc cs1 ss0 st1 rfl rfl
          (by omega) (Nat.succ_pos _)]
    simp only [PMF.map_bind, PMF.bind_map, Function.comp_def, ↓reduceIte]
    refine congrArg _ (funext fun out? => ?_)
    let st2 : M.State :=
      { s with clientPK := some (p, pk), pendingClient := none, cMsg := none, ready := out? }
    change (Machine.closeEval (M.runFrom _ st2)).map Prod.fst = _
    rw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_corruptRouter_real_party1]
    simp only [plainVOPRFOnInput, h10, ↓reduceIte, ProbComp.eval_pure]
    change PMF.map Prod.fst
      ((PMF.pure ((out?.map .value : Option (VOPRFOutput Param Key)), st2)).bind _) = _
    rw [PMF.pure_bind]
    cases out? with
    | none =>
      simp only [Option.map_none, reduceCtorEq, ↓reduceIte, Machine.runFrom_pure,
        Machine.closeEval_pure, PMF.pure_map]
      rfl
    | some v =>
      by_cases heq : v = y
      · subst heq
        simp only [Option.map_some, ↓reduceIte]
        exact closeEval_real_evalLoop P κ p sk pk rest st2 rfl rfl
      · simp only [Option.map_some, Option.some.injEq, heq, ↓reduceIte, Machine.runFrom_pure,
          Machine.closeEval_pure, PMF.pure_map]
        rfl

/-- Exact real-world execution law: running `corruptServerEnv P inputs` against `P.toProtocol`
with `dummyAdversary` at `C = {0}` has the exact same output distribution as `P.multiEvalRun`. -/
public theorem eval_exec_real_corruptServerEnv {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (inputs : List (List Bool)) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) {0} (corruptServerEnv P inputs) κ z).eval =
      (P.multiEvalRun κ inputs).eval := by
  let M := corruptRouter ({0} : Finset (Fin 2)) (P.toProtocol κ ({0} : Finset (Fin 2)))
  rw [exec_dummyAdversary, Machine.run, Machine.closeProgram, Machine.link,
    corruptServerEnv, PlainVOPRFProtocol.multiEvalRun]
  change (Machine.closeEval
    (ProbOracleComp.sample M.init >>= fun s0 =>
      Prod.fst <$> M.runFrom (do
        let pkTup ← ProbOracleComp.sample (P.keygen κ)
        let targets ← ProbOracleComp.sample (P.sampleTargets κ pkTup.2.1 inputs)
        let _ ← queryAdv (Sum.inr (PlainVOPRFNetQ.publishPK pkTup.1 pkTup.2.2))
        corruptServerEvalLoop P κ pkTup.2.1 targets) s0)) = _
  rw [Machine.closeEval_bind, Machine.closeEval_sample]
  have hinit : M.init.eval = (P.keygen κ).eval.map fun ⟨p, sk, pk⟩ =>
      ({ param := p, sk := sk, pk := pk } : M.State) := by
    dsimp only [M, corruptRouter, PlainVOPRFProtocol.toProtocol]
    rw [ProbComp.eval_bind]
    exact PMF.ext fun _ => by simp [PMF.map_apply, PMF.bind_apply, ProbComp.eval_pure]
  rw [hinit, PMF.bind_map]
  simp only [Machine.closeEval_map, Machine.runFrom_bind, Machine.closeEval_bind,
    PMF.map_bind, Machine.runFrom_sample, Machine.closeEval_sample, ProbComp.eval_bind,
    Function.comp_def, PMF.bind_map]
  refine (congrArg ((P.keygen κ).eval.bind) (funext fun ⟨p0, sk0, pk0⟩ =>
    congrArg ((P.keygen κ).eval.bind) (funext fun ⟨p, sk, pk⟩ =>
      congrArg ((P.sampleTargets κ sk inputs).eval.bind) (funext fun targets => ?_)))).trans
    (PMF.bind_const _ _)
  have hstep := closeEval_corruptRouter_real_net P κ (.publishPK p pk)
    { param := p0, sk := sk0, pk := pk0 }
  simp only [plainVOPRFOnNet, Option.isNone_none, ↓reduceIte, ProbComp.eval_pure,
    PMF.pure_map] at hstep
  rw [hstep, PMF.pure_bind]
  exact closeEval_real_evalLoop P κ p sk pk targets _ rfl rfl

/-- Real-world success probability of `corruptServerEnv P inputs` equals `P.multiAcceptProb`. -/
public theorem succProbability_exec_real_corruptServerEnv {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (inputs : List (List Bool)) (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec P.toProtocol (dummyAdversary 2 _ _) {0} (corruptServerEnv P inputs) κ z).eval =
      P.multiAcceptProb κ inputs := by
  rw [eval_exec_real_corruptServerEnv, PlainVOPRFProtocol.multiAcceptProb]

end Cslib.Crypto.Protocols.UC.VOPRF
