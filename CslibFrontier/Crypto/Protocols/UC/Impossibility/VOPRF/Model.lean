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
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model VOPRF Protocol Class and Corrupted-Server Experiment

This module defines `PlainVOPRFProtocol` (fixed `extraRounds + 1` client-then-server message
rounds per oblivious evaluation, explicit `publishPK` delivery, direct server evaluation
`serverDirect`, and no random oracle, CRS, or trusted setup), its UC `Protocol` embedding
`PlainVOPRFProtocol.toProtocol`, the standalone honest agreement experiment `multiEvalRun`, the
corrupted-server distinguishing environments `corruptServerEnv` and `corruptServerEnvSeq` at
`C = {0}`, their call and adversary-port query budgets, and their exact real-world execution laws.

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
* `Cslib.Crypto.Protocols.UC.VOPRF.length_seqInputs`,
  `Cslib.Crypto.Protocols.UC.VOPRF.nodup_seqInputs`,
  `Cslib.Crypto.Protocols.UC.VOPRF.sampleTargets_mem_support`,
  `Cslib.Crypto.Protocols.UC.VOPRF.advBounded_corruptServerEvalLoop`,
  `Cslib.Crypto.Protocols.UC.VOPRF.corruptServerEnv_extQueryBounded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.corruptServerEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.corruptServerEnvSeq_polyBounded`: environment budgets.
* `Cslib.Crypto.Protocols.UC.VOPRF.eval_exec_real_corruptServerEnv`,
  `Cslib.Crypto.Protocols.UC.VOPRF.succProbability_exec_real_corruptServerEnv`: real-world laws.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Polynomial
open Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Plain-model VOPRF protocol interface -/

/-- Network queries for a plain-model two-party VOPRF protocol (no ROM, CRS, or setup). -/
inductive PlainVOPRFNetQ (Param Key MsgC MsgS : Type) : Type
  /-- Read client-visible status: `(clientPK, allowed, pending.isSome)`. -/
  | status
  /-- Deliver public parameters and server public key to honest client `1` (write-once). -/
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
inductive PlainVOPRFNetR (Param Key MsgC MsgS : Type) : Type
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
per oblivious evaluation and no random oracle, CRS, or trusted setup. -/
structure PlainVOPRFProtocol (Param Key Sk MsgC MsgS : Type) where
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
structure PlainVOPRFState (Param Key Sk MsgC MsgS ClientState ServerState : Type) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Server public parameters. -/
  param : Param
  /-- Server secret key. -/
  sk : Sk
  /-- Server public key. -/
  pk : Key
  /-- Write-once public parameters and key delivered to honest client `1`. -/
  clientPK : Option (Param × Key) := none
  /-- Static corruption flag for server `0`. -/
  serverCorrupt : Bool
  /-- Static corruption flag for client `1`. -/
  clientCorrupt : Bool
  /-- Evaluations authorized by server `0`. -/
  allowed : ℕ := 0
  /-- Honest-server tickets consumed by corrupted client evaluations. -/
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
@[expose] def PlainVOPRFState.toNetStatus
    {Param Key Sk MsgC MsgS ClientState ServerState : Type}
    (s : PlainVOPRFState Param Key Sk MsgC MsgS ClientState ServerState) :
    PlainVOPRFNetR Param Key MsgC MsgS :=
  .status s.clientPK s.allowed s.pendingClient.isSome

/-- Party-port transition of `PlainVOPRFProtocol.toProtocol`. -/
@[expose] def plainVOPRFOnInput {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (i : Fin 2) (x : VOPRFInput)
    (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) :
    ProbComp (Option (VOPRFOutput Param Key) ×
      PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) :=
  if i = 0 then
    match x with
    | .params => pure (s.clientPK.map fun (p, pk) => .params p pk, s)
    | .allow => pure (none, { s with allowed := s.allowed + 1 })
    | .serverEval inp => do
      let y ← P.serverDirect s.secParam s.sk inp
      return (some (.value y), s)
    | .eval _ | .poll => pure (none, s)
  else
    match x with
    | .params => pure (s.clientPK.map fun (p, pk) => .params p pk, s)
    | .eval inp =>
      if s.clientCorrupt then
        if !s.serverCorrupt ∧ s.used < s.allowed then do
          let y ← P.serverDirect s.secParam s.sk inp
          return (some (.value y), { s with used := s.used + 1 })
        else pure (none, s)
      else
        match s.pendingClient, s.clientPK with
        | none, some (p, pk) => do
          let cs0 ← P.initClient s.secParam p pk inp
          let (mc, cs1) ← P.clientMsg s.secParam 0 cs0
          return (none, {
            s with pendingClient := some (0, cs1), cMsg := some (0, mc), ready := none
          })
        | _, _ => pure (none, s)
    | .poll => pure (s.ready.map .value, s)
    | .serverEval _ | .allow => pure (none, s)

/-- Network-port transition of `PlainVOPRFProtocol.toProtocol`. -/
@[expose] def plainVOPRFOnNet {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (q : PlainVOPRFNetQ Param Key MsgC MsgS)
    (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) :
    ProbComp (PlainVOPRFNetR Param Key MsgC MsgS ×
      PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) :=
  match q with
  | .status => pure (s.toNetStatus, s)
  | .publishPK p pk =>
    if s.clientPK.isNone then
      let s' := { s with clientPK := some (p, pk) }
      pure (s'.toNetStatus, s')
    else pure (s.toNetStatus, s)
  | .readClientMsg => pure (.clientMsg s.cMsg, s)
  | .deliverServerMsg r ms =>
    match s.pendingClient with
    | some (rCur, cs) =>
      if rCur = r then do
        let (out?, cs1) ← P.clientRecv s.secParam r ms cs
        if r + 1 < P.extraRounds + 1 then do
          let (mc, cs2) ← P.clientMsg s.secParam (r + 1) cs1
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
    if !s.serverCorrupt then
      match s.pendingServer with
      | none =>
        if r = 0 ∧ s.used < s.allowed then do
          let ss0 ← P.initServer s.secParam s.sk
          let (ms, ss1) ← P.serverMsg s.secParam s.sk 0 mc ss0
          let active := if 1 < P.extraRounds + 1 then some (1, ss1) else none
          return (.ack true, {
            s with used := s.used + 1, pendingServer := active, sMsg := some (0, ms)
          })
        else pure (.ack false, s)
      | some (rCur, ss) =>
        if rCur = r then do
          let (ms, ss1) ← P.serverMsg s.secParam s.sk r mc ss
          let active := if r + 1 < P.extraRounds + 1 then some (r + 1, ss1) else none
          return (.ack true, { s with pendingServer := active, sMsg := some (r, ms) })
        else pure (.ack false, s)
    else pure (.ack false, s)

/-- Embed a plain-model VOPRF protocol into UC `Protocol`. -/
@[expose] def PlainVOPRFProtocol.toProtocol {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) :
    Protocol 2 VOPRFInput (VOPRFOutput Param Key)
      (PlainVOPRFNetQ Param Key MsgC MsgS) (PlainVOPRFNetR Param Key MsgC MsgS) :=
  fun κ C =>
    { State := PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState
      init := do
        let (p, sk, pk) ← P.keygen κ
        return {
          secParam := κ, param := p, sk := sk, pk := pk
          serverCorrupt := decide ((0 : Fin 2) ∈ C)
          clientCorrupt := decide ((1 : Fin 2) ∈ C)
        }
      handle := fun q =>
        match q with
        | .inl (i, x) => StateT.mk fun s => ProbOracleComp.sample (plainVOPRFOnInput P i x s)
        | .inr qn => StateT.mk fun s => ProbOracleComp.sample (plainVOPRFOnNet P qn s) }

/-! ### Protocol call budgets -/

private theorem plainVOPRFOnInput_isQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    {bE bIC bCM : ℕ} (i : Fin 2) (x : VOPRFInput)
    (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState)
    (hE : ∀ sk inp, (P.serverDirect s.secParam sk inp).IsQueryBounded bE)
    (hIC : ∀ p pk inp, (P.initClient s.secParam p pk inp).IsQueryBounded bIC)
    (hCM : ∀ r cs, (P.clientMsg s.secParam r cs).IsQueryBounded bCM) :
    (plainVOPRFOnInput P i x s).IsQueryBounded (max bE (bIC + bCM)) := by
  by_cases hi : i = 0 <;> simp only [plainVOPRFOnInput, hi, ↓reduceIte] <;> cases x
  · exact .pure _ _
  · exact (hE _ _).bind_pure.mono (le_max_left _ _)
  · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _
  · dsimp only
    split_ifs
    · exact (hE _ _).bind_pure.mono (le_max_left _ _)
    · exact .pure _ _
    · cases s.pendingClient with
      | some _ => exact .pure _ _
      | none =>
        cases s.clientPK with
        | none => exact .pure _ _
        | some _ =>
          exact ((hIC _ _ _).bind fun _ => (hCM _ _).bind_pure).mono (le_max_right _ _)
  · exact .pure _ _

private theorem plainVOPRFOnNet_isQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    {bCM bCR bIS bSM : ℕ} (q : PlainVOPRFNetQ Param Key MsgC MsgS)
    (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState)
    (hCM : ∀ r cs, (P.clientMsg s.secParam r cs).IsQueryBounded bCM)
    (hCR : ∀ r ms cs, (P.clientRecv s.secParam r ms cs).IsQueryBounded bCR)
    (hIS : ∀ sk, (P.initServer s.secParam sk).IsQueryBounded bIS)
    (hSM : ∀ sk r mc ss, (P.serverMsg s.secParam sk r mc ss).IsQueryBounded bSM) :
    (plainVOPRFOnNet P q s).IsQueryBounded (max (bCR + bCM) (bIS + bSM)) := by
  cases q with
  | status => exact .pure _ _
  | publishPK _ _ => dsimp only [plainVOPRFOnNet]; split_ifs <;> exact .pure _ _
  | readClientMsg => exact .pure _ _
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
        by_cases hlt : r + 1 < P.extraRounds + 1
        · rw [ite_eq_left hlt]
          exact (hCM _ _).bind_pure
        · rw [ite_eq_right hlt]
          exact (OracleComp.IsCostBounded.pure _ bCM).mono le_rfl
      · rw [ite_eq_right hr]
        exact .pure _ _
  | readServerMsg => exact .pure _ _
  | deliverClientMsg r mc =>
    dsimp only [plainVOPRFOnNet]
    cases hsc : s.serverCorrupt with
    | true => exact .pure _ _
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      cases s.pendingServer with
      | none =>
        dsimp only
        by_cases h0 : r = 0 ∧ s.used < s.allowed
        · rw [ite_eq_left h0]
          exact ((hIS _).bind fun _ => (hSM _ _ _ _).bind_pure).mono (le_max_right _ _)
        · rw [ite_eq_right h0]
          exact .pure _ _
      | some pCur =>
        rcases pCur with ⟨rCur, ss⟩
        dsimp only
        by_cases hr : rCur = r
        · rw [ite_eq_left hr]
          exact ((hSM _ _ _ _).bind_pure).mono
            (le_trans (Nat.le_add_left _ _) (le_max_right _ _))
        · rw [ite_eq_right hr]
          exact .pure _ _

/-- Per-activation call bound for `PlainVOPRFProtocol.toProtocol`. -/
theorem PlainVOPRFProtocol.toProtocol_isBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    {bK bE bIC bCM bCR bIS bSM : ℕ} (κ : ℕ) (C : Finset (Fin 2))
    (hK : (P.keygen κ).IsQueryBounded bK)
    (hE : ∀ κ' sk x, (P.serverDirect κ' sk x).IsQueryBounded bE)
    (hIC : ∀ κ' p pk x, (P.initClient κ' p pk x).IsQueryBounded bIC)
    (hCM : ∀ κ' r cs, (P.clientMsg κ' r cs).IsQueryBounded bCM)
    (hCR : ∀ κ' r ms cs, (P.clientRecv κ' r ms cs).IsQueryBounded bCR)
    (hIS : ∀ κ' sk, (P.initServer κ' sk).IsQueryBounded bIS)
    (hSM : ∀ κ' sk r mc ss, (P.serverMsg κ' sk r mc ss).IsQueryBounded bSM) :
    (P.toProtocol κ C).IsBounded
      (max bK (max (max bE (bIC + bCM)) (max (bCR + bCM) (bIS + bSM)))) := by
  refine ⟨hK.bind_pure.mono (le_max_left _ _), fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | qn
  · refine (Machine.isQueryBounded_sample (program := plainVOPRFOnInput P i x s) ?_).mono
      (le_trans (le_max_left _ _) (le_max_right _ _))
    exact plainVOPRFOnInput_isQueryBounded P i x s (hE _) (hIC _) (hCM _)
  · refine (Machine.isQueryBounded_sample (program := plainVOPRFOnNet P qn s) ?_).mono
      (le_trans (le_max_right _ _) (le_max_right _ _))
    exact plainVOPRFOnNet_isQueryBounded P qn s (hCM _) (hCR _) (hIS _) (hSM _)

/-- Polynomial call bound for `PlainVOPRFProtocol.toProtocol` when per-step subroutines have
constant call bounds across `secParam` and `keygen` is bounded by `pK`. -/
theorem PlainVOPRFProtocol.toProtocol_polyBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    {pK : Polynomial ℕ} {bE bIC bCM bCR bIS bSM : ℕ}
    (hK : ∀ κ, (P.keygen κ).IsQueryBounded (pK.eval κ))
    (hE : ∀ κ' sk x, (P.serverDirect κ' sk x).IsQueryBounded bE)
    (hIC : ∀ κ' p pk x, (P.initClient κ' p pk x).IsQueryBounded bIC)
    (hCM : ∀ κ' r cs, (P.clientMsg κ' r cs).IsQueryBounded bCM)
    (hCR : ∀ κ' r ms cs, (P.clientRecv κ' r ms cs).IsQueryBounded bCR)
    (hIS : ∀ κ' sk, (P.initServer κ' sk).IsQueryBounded bIS)
    (hSM : ∀ κ' sk r mc ss, (P.serverMsg κ' sk r mc ss).IsQueryBounded bSM) :
    P.toProtocol.PolyBounded (pK + C (bE + bIC + bCM + bCR + bIS + bSM)) := by
  intro κ C
  refine (P.toProtocol_isBounded κ C (hK κ) hE hIC hCM hCR hIS hSM).mono ?_
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  omega

/-! ### Honest agreement experiment and corrupted-server environment -/

/-- Run `rem` consecutive client-server rounds starting at round `r` with outgoing message `mc`. -/
@[expose] def PlainVOPRFProtocol.evalRoundLoop {Param Key Sk MsgC MsgS : Type}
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
@[expose] def PlainVOPRFProtocol.sampleTargets {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (κ : ℕ) (sk : Sk) : List (List Bool) → ProbComp (List (List Bool × ℕ))
  | [] => pure []
  | x :: xs => do
    let y ← P.serverDirect κ sk x
    let rest ← P.sampleTargets κ sk xs
    return (x, y) :: rest

/-- Sequentially run honest interactive evaluations against pre-sampled `(x, y)` targets and
return `true` iff every evaluation returns `some y`. -/
@[expose] def PlainVOPRFProtocol.multiEvalLoop {Param Key Sk MsgC MsgS : Type}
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
@[expose] def PlainVOPRFProtocol.multiEvalRun {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (κ : ℕ) (inputs : List (List Bool)) : ProbComp Bool := do
  let (p, sk, pk) ← P.keygen κ
  let targets ← P.sampleTargets κ sk inputs
  P.multiEvalLoop κ p sk pk targets

/-- Multi-input agreement probability of `P` on `inputs` at security parameter `kappa`. -/
@[expose] noncomputable def PlainVOPRFProtocol.multiAcceptProb {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (κ : ℕ) (inputs : List (List Bool)) : ℝ≥0 :=
  Game.succProbability (P.multiEvalRun κ inputs).eval

/-- Single-input agreement probability of `P` on `x` at security parameter `kappa`. -/
@[expose] noncomputable def PlainVOPRFProtocol.acceptProb {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (κ : ℕ) (x : List Bool) : ℝ≥0 :=
  P.multiAcceptProb κ [x]

/-- Drive `rem` client-server message rounds against the network port in `corruptServerEnv`. -/
@[expose] def corruptServerRoundLoop {Param Key Sk MsgC MsgS : Type}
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
@[expose] def corruptServerEvalLoop {Param Key Sk MsgC MsgS : Type}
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
@[expose] def corruptServerEnv {Param Key Sk MsgC MsgS : Type}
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
@[expose] def seqInputs (n : ℕ) : List (List Bool) :=
  (List.range n).map fun i => List.replicate i true

/-- `seqInputs n` has length `n`. -/
@[simp] theorem length_seqInputs (n : ℕ) : (seqInputs n).length = n := by
  simp [seqInputs]

/-- `seqInputs n` consists of pairwise distinct inputs. -/
theorem nodup_seqInputs (n : ℕ) : (seqInputs n).Nodup :=
  List.nodup_range.map fun _ _ h => by simpa using congrArg List.length h

/-- Environment family running `corruptServerEnv P (seqInputs (kappa + 1))` at `kappa`. -/
@[expose] def corruptServerEnvSeq {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) :
    Environment 2 VOPRFInput (VOPRFOutput Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)) :=
  fun κ z => corruptServerEnv P (seqInputs (κ + 1)) κ z

/-! ### Environment query budgets -/

private theorem oracle_isQueryBounded_sample {n : ℕ} {In Out AdvQ AdvR α : Type} {b : ℕ}
    (p : ProbComp α) (hp : p.IsQueryBounded b) :
    OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := execSpec n In Out AdvQ AdvR) p) b :=
  by
  induction p generalizing b with
  | pure a => exact .pure a b
  | liftBind q k ih =>
    have ⟨hpos, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hpos, fun r => ih r (hk r)⟩

private theorem isCostBounded_sample_bind_on_support {n : ℕ} {In Out AdvQ AdvR α β : Type}
    {cost : (Fin n × In ⊕ AdvQ) → ℕ} {b : ℕ} (p : ProbComp α)
    (k : α → ProbOracleComp (execSpec n In Out AdvQ AdvR) β)
    (hk : ∀ a ∈ p.eval.support,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (k a) b) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (ProbOracleComp.sample p >>= k) b := by
  induction p with
  | pure a =>
    exact hk a (by simp)
  | liftBind q f ih =>
    refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le _, fun r => ?_⟩
    exact ih r fun a ha => hk a (by
      change a ∈ (ProbComp.eval (OracleComp.query q >>= f)).support
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
      exact ⟨r, by
        have h : r ∈ (ProbComp.unifFin q).support := ProbComp.mem_support_unifFin q r
        rw [← ProbComp.support_eval] at h
        exact h, ha⟩)

private theorem isQueryBounded_sample_bind_on_support {n : ℕ} {In Out AdvQ AdvR α β : Type}
    {b₁ b₂ : ℕ} (p : ProbComp α) (hp : p.IsQueryBounded b₁)
    (k : α → ProbOracleComp (execSpec n In Out AdvQ AdvR) β)
    (hk : ∀ a ∈ p.eval.support, OracleComp.IsQueryBounded (k a) b₂) :
    OracleComp.IsQueryBounded (ProbOracleComp.sample p >>= k) (b₁ + b₂) := by
  induction p generalizing b₁ with
  | pure a =>
    exact (hk a (by simp)).mono (Nat.le_add_left _ _)
  | liftBind q f ih =>
    have ⟨hpos, hf⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by omega, fun r => ?_⟩
    have hr := ih r (hf r) fun a ha => hk a (by
      change a ∈ (ProbComp.eval (OracleComp.query q >>= f)).support
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
      exact ⟨r, by
        have h : r ∈ (ProbComp.unifFin q).support := ProbComp.mem_support_unifFin q r
        rw [← ProbComp.support_eval] at h
        exact h, ha⟩)
    exact hr.mono (by omega)

private theorem sampleTargets_isQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) {bE : ℕ} (κ : ℕ) (sk : Sk)
    (hE : ∀ inp, (P.serverDirect κ sk inp).IsQueryBounded bE) :
    ∀ inputs, (P.sampleTargets κ sk inputs).IsQueryBounded (inputs.length * bE)
  | [] => by
    simp only [PlainVOPRFProtocol.sampleTargets, List.length_nil, zero_mul]
    exact .pure _ _
  | x :: xs => by
    have ih := sampleTargets_isQueryBounded P κ sk hE xs
    refine ((hE x).bind fun _ => ih.bind_pure).mono ?_
    simp [Nat.succ_mul, Nat.add_comm]

/-- Every target list sampled by `sampleTargets` has `inputs` as its first projection. -/
theorem sampleTargets_mem_support {Param Key Sk MsgC MsgS : Type}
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
    cases rMsg with
    | inl _ => exact .pure _ _
    | inr r =>
      cases r with
      | clientMsg opt =>
        cases opt with
        | none => exact .pure _ _
        | some _ =>
          refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun _ => ?_).mono
            (show 0 + (1 + 2 * rem) ≤ 1 + 2 * rem by omega)
          exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            corruptServerRoundLoop_extQueryBounded P κ sk rem _
      | _ => exact .pure _ _

private theorem corruptServerEvalLoop_extQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (sk : Sk) :
    ∀ targets, ProbOracleComp.IsQueryBounded (corruptServerEvalLoop P κ sk targets)
      (2 * targets.length * (P.extraRounds + 2))
  | [] => by
    simp only [corruptServerEvalLoop, List.length_nil, mul_zero, zero_mul]
    exact .pure _ _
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
    cases ok with
    | false => exact .pure _ _
    | true =>
      refine (ProbOracleComp.IsQueryBounded.query _).bind fun out? => ?_
      cases out? with
      | none => exact .pure _ _
      | some o =>
        cases o with
        | value v =>
          by_cases hv : v = y
          · simp only [hv, ↓reduceIte]
            simpa only [mul_assoc] using corruptServerEvalLoop_extQueryBounded P κ sk rest
          · simp only [hv, ↓reduceIte]
            exact .pure _ _
        | _ => exact .pure _ _

/-- Exact external-query budget of `corruptServerEnv` (independent of private coin draws). -/
theorem corruptServerEnv_extQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (inputs : List (List Bool))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptServerEnv P inputs κ z)
      (1 + 2 * inputs.length * (P.extraRounds + 2)) := by
  dsimp only [corruptServerEnv]
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun pkTup => ?_).mono
    (show 0 + (1 + 2 * inputs.length * (P.extraRounds + 2)) ≤ _ by omega)
  refine isCostBounded_sample_bind_on_support _ _ fun targets htargets => ?_
  have hlen : targets.length = inputs.length := by
    have := congrArg List.length (sampleTargets_mem_support P κ pkTup.2.1 htargets)
    simpa using this
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_
  simpa only [hlen] using corruptServerEvalLoop_extQueryBounded P κ pkTup.2.1 targets

private theorem corruptServerRoundLoop_isQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) {bSM : ℕ} (κ : ℕ) (sk : Sk)
    (hSM : ∀ r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded bSM) :
    ∀ rem ss, OracleComp.IsQueryBounded (corruptServerRoundLoop P κ sk rem ss) (rem * (bSM + 2))
  | 0, _ => by simp only [corruptServerRoundLoop, zero_mul]; exact .pure _ _
  | rem + 1, ss => by
    dsimp only [corruptServerRoundLoop]
    have hstep : 1 + (bSM + (1 + rem * (bSM + 2))) ≤ (rem + 1) * (bSM + 2) := by
      simp only [Nat.succ_mul]; omega
    have hq : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := VOPRFInput)
        (Out := VOPRFOutput Param Key)
        (AdvQ := RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
        (AdvR := RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS))
        (.inr .readClientMsg)) 1 := OracleComp.IsCostBounded.query _
    refine (hq.bind fun rMsg => ?_).mono hstep
    cases rMsg with
    | inl _ => exact .pure _ _
    | inr r =>
      cases r with
      | clientMsg opt =>
        cases opt with
        | none => exact .pure _ _
        | some pMsg =>
          rcases pMsg with ⟨r, mc⟩
          refine (oracle_isQueryBounded_sample _ (hSM r mc ss)).bind fun pOut => ?_
          have hq2 : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := VOPRFInput)
              (Out := VOPRFOutput Param Key)
              (AdvQ := RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
              (AdvR := RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS))
              (.inr (.deliverServerMsg r pOut.1))) 1 := OracleComp.IsCostBounded.query _
          exact hq2.bind fun _ =>
            corruptServerRoundLoop_isQueryBounded P κ sk hSM rem pOut.2
      | _ => exact .pure _ _

private theorem corruptServerEvalLoop_isQueryBounded {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) {bIS bSM : ℕ} (κ : ℕ) (sk : Sk)
    (hIS : (P.initServer κ sk).IsQueryBounded bIS)
    (hSM : ∀ r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded bSM) :
    ∀ targets, OracleComp.IsQueryBounded (corruptServerEvalLoop P κ sk targets)
      (targets.length * (bIS + (P.extraRounds + 1) * (bSM + 2) + 2))
  | [] => by simp only [corruptServerEvalLoop, List.length_nil, zero_mul]; exact .pure _ _
  | (x, y) :: rest => by
    dsimp only [corruptServerEvalLoop]
    have hstep : 1 + (bIS + ((P.extraRounds + 1) * (bSM + 2) +
        (1 + rest.length * (bIS + (P.extraRounds + 1) * (bSM + 2) + 2)))) ≤
        (rest.length + 1) * (bIS + (P.extraRounds + 1) * (bSM + 2) + 2) := by
      simp only [Nat.succ_mul]; omega
    have hq : OracleComp.IsQueryBounded (queryParty (n := 2) (In := VOPRFInput)
        (Out := VOPRFOutput Param Key)
        (AdvQ := RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
        (AdvR := RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS))
        1 (.eval x)) 1 := OracleComp.IsCostBounded.query _
    refine (hq.bind fun _ => ?_).mono hstep
    refine (oracle_isQueryBounded_sample _ hIS).bind fun ss0 => ?_
    refine (corruptServerRoundLoop_isQueryBounded P κ sk hSM (P.extraRounds + 1) ss0).bind
      fun ok => ?_
    cases ok with
    | false => exact .pure _ _
    | true =>
      have hq2 : OracleComp.IsQueryBounded (queryParty (n := 2) (In := VOPRFInput)
          (Out := VOPRFOutput Param Key)
          (AdvQ := RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
          (AdvR := RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS))
          1 .poll) 1 := OracleComp.IsCostBounded.query _
      refine hq2.bind fun out? => ?_
      cases out? with
      | none => exact .pure _ _
      | some o =>
        cases o with
        | value v =>
          by_cases hv : v = y
          · simp only [hv, ↓reduceIte]
            exact corruptServerEvalLoop_isQueryBounded P κ sk hIS hSM rest
          · simp only [hv, ↓reduceIte]
            exact .pure _ _
        | _ => exact .pure _ _

/-- Total oracle- and sample-call budget of `corruptServerEnv P inputs kappa z`. -/
theorem corruptServerEnv_isQueryBounded {Param Key Sk MsgC MsgS : Type}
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
  refine (oracle_isQueryBounded_sample _ hK).bind fun pkTup => ?_
  refine isQueryBounded_sample_bind_on_support (P.sampleTargets κ pkTup.2.1 inputs)
    (sampleTargets_isQueryBounded P κ pkTup.2.1 (hE _) inputs) _ fun targets htargets => ?_
  have hlen : targets.length = inputs.length := by
    have := congrArg List.length (sampleTargets_mem_support P κ pkTup.2.1 htargets)
    simpa using this
  have hq : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := VOPRFInput)
      (Out := VOPRFOutput Param Key)
      (AdvQ := RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (AdvR := RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS))
      (.inr (.publishPK pkTup.1 pkTup.2.2))) 1 := OracleComp.IsCostBounded.query _
  refine hq.bind fun _ => ?_
  simpa only [hlen] using
    corruptServerEvalLoop_isQueryBounded P κ pkTup.2.1 (hIS _) (hSM _) targets

/-- Polynomial call budget for `corruptServerEnvSeq P`. -/
theorem corruptServerEnvSeq_polyBounded {Param Key Sk MsgC MsgS : Type}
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
  | 0, _ => trivial
  | rem + 1, ss => by
    refine ⟨by omega, fun rMsg => ?_⟩
    cases rMsg with
    | inl _ => trivial
    | inr r =>
      cases r with
      | clientMsg opt =>
        cases opt with
        | none => trivial
        | some _ =>
          refine AdvBounded.sample_bind _ _ fun ⟨_, ss'⟩ => ⟨by omega, fun _ => ?_⟩
          exact AdvBounded.mono (by omega) (advBounded_roundLoop P κ sk rem ss')
      | _ => trivial

/-- Adversary-port query budget for `corruptServerEvalLoop`. -/
theorem advBounded_corruptServerEvalLoop {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (sk : Sk) :
    ∀ targets, AdvBounded (2 * targets.length * (P.extraRounds + 1))
      (corruptServerEvalLoop P κ sk targets)
  | [] => trivial
  | (_, y) :: rest => by
    intro _
    refine AdvBounded.sample_bind _ _ fun ss0 => ?_
    refine AdvBounded.mono (show 2 * (P.extraRounds + 1) +
        2 * rest.length * (P.extraRounds + 1) ≤
        2 * (rest.length + 1) * (P.extraRounds + 1) by ring_nf; omega)
      (AdvBounded.bind (corruptServerRoundLoop P κ sk (P.extraRounds + 1) ss0) _
        (advBounded_roundLoop P κ sk (P.extraRounds + 1) ss0) fun ok => ?_)
    cases ok with
    | false => trivial
    | true =>
      intro out?
      cases out? with
      | none => trivial
      | some o =>
        cases o with
        | value v =>
          by_cases hv : v = y
          · change AdvBounded _ (if v = y then corruptServerEvalLoop P κ sk rest else pure false)
            rw [ite_eq_left hv]
            exact advBounded_corruptServerEvalLoop P κ sk rest
          · change AdvBounded _ (if v = y then corruptServerEvalLoop P κ sk rest else pure false)
            rw [ite_eq_right hv]
            trivial
        | _ => trivial

/-! ### Exact real-world execution laws -/

private theorem closeEval_corruptRouter_real_party1 {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (x : VOPRFInput)
    (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) :
    Machine.closeEval ((corruptRouter {0} (P.toProtocol κ {0})).runFrom (queryParty 1 x) s) =
      (plainVOPRFOnInput P 1 x s).eval := by
  let M := corruptRouter ({0} : Finset (Fin 2)) (P.toProtocol κ ({0} : Finset (Fin 2)))
  let st : M.State := s
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  change Machine.closeEval (M.runFrom (queryParty 1 x) st) = _
  rw [queryParty, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ h1]
  change Machine.closeEval (ProbOracleComp.sample (plainVOPRFOnInput P 1 x s)) = _
  rw [Machine.closeEval_sample]

private theorem closeEval_corruptRouter_real_net {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ)
    (q : PlainVOPRFNetQ Param Key MsgC MsgS)
    (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) :
    Machine.closeEval ((corruptRouter {0} (P.toProtocol κ {0})).runFrom (queryAdv (.inr q)) s) =
      (plainVOPRFOnNet P q s).eval.map fun (r, s') => (.inr r, s') := by
  let M := corruptRouter ({0} : Finset (Fin 2)) (P.toProtocol κ ({0} : Finset (Fin 2)))
  let st : M.State := s
  change Machine.closeEval (M.runFrom (queryAdv (.inr q)) st) = _
  rw [queryAdv, Machine.runFrom_query, corruptRouter_handle_inr_inr]
  have hrun : ((Sum.inr : PlainVOPRFNetR Param Key MsgC MsgS →
        Option (VOPRFOutput Param Key) ⊕ PlainVOPRFNetR Param Key MsgC MsgS) <$>
        (P.toProtocol κ ({0} : Finset (Fin 2))).handle (Sum.inr q)).run st =
      (fun (r, s') => (Sum.inr r, s')) <$> ProbOracleComp.sample (plainVOPRFOnNet P q s) := by
    simp only [PlainVOPRFProtocol.toProtocol, Functor.map, StateT.map, StateT.run,
      ProbOracleComp.sample, bind_pure_comp]; rfl
  exact (congrArg Machine.closeEval hrun).trans (by
    rw [Machine.closeEval_map, Machine.closeEval_sample]; rfl)

private theorem closeEval_real_roundLoop {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (sk : Sk) :
    ∀ (rem r : ℕ) (mc : MsgC) (cs : P.ClientState) (ss : P.ServerState)
      (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState),
      s.secParam = κ → s.pendingClient = some (r, cs) → s.cMsg = some (r, mc) →
      r + rem = P.extraRounds + 1 → 0 < rem →
      Machine.closeEval
        ((corruptRouter {0} (P.toProtocol κ {0})).runFrom
          (corruptServerRoundLoop P κ sk rem ss) s) =
        (P.evalRoundLoop κ sk rem r mc cs ss).eval.map fun out? =>
          (true, { s with pendingClient := none, cMsg := none, ready := out? })
  | 0, _, _, _, _, _, _, _, _, _, hpos => absurd hpos (Nat.not_lt_zero 0)
  | 1, r, mc, cs, ss, s, hκ, hpend, hcmsg, hsum, _ => by
    let M := corruptRouter ({0} : Finset (Fin 2)) (P.toProtocol κ ({0} : Finset (Fin 2)))
    let st : M.State := s
    have hnot : ¬ (r + 1 < P.extraRounds + 1) := by omega
    change Machine.closeEval (M.runFrom (corruptServerRoundLoop P κ sk 1 ss) st) = _
    dsimp only [corruptServerRoundLoop, PlainVOPRFProtocol.evalRoundLoop]
    rw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_corruptRouter_real_net]
    simp only [plainVOPRFOnNet, hcmsg, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    change (Machine.closeEval (M.runFrom
      (ProbOracleComp.sample (P.serverMsg κ sk r mc ss) >>= fun p =>
        queryAdv (.inr (.deliverServerMsg r p.1)) >>= fun _ => pure true) st)) = _
    rw [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_sample,
      Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map, ProbComp.eval_bind,
      PMF.map_bind]
    congr 1; funext ⟨ms, ss'⟩
    simp only [Function.comp_def]
    rw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_corruptRouter_real_net]
    simp only [plainVOPRFOnNet, hpend, ↓reduceIte, hκ, hnot, ProbComp.eval_bind, PMF.map_bind,
      PMF.bind_bind, Machine.runFrom_pure, Machine.closeEval_pure, ProbComp.eval_pure,
      PMF.pure_bind, PMF.pure_map]
  | rem + 2, r, mc, cs, ss, s, hκ, hpend, hcmsg, hsum, _ => by
    let M := corruptRouter ({0} : Finset (Fin 2)) (P.toProtocol κ ({0} : Finset (Fin 2)))
    let st : M.State := s
    have hlt : r + 1 < P.extraRounds + 1 := by omega
    change Machine.closeEval (M.runFrom (corruptServerRoundLoop P κ sk (rem + 2) ss) st) = _
    dsimp only [corruptServerRoundLoop, PlainVOPRFProtocol.evalRoundLoop]
    rw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_corruptRouter_real_net]
    simp only [plainVOPRFOnNet, hcmsg, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    change (Machine.closeEval (M.runFrom
      (ProbOracleComp.sample (P.serverMsg κ sk r mc ss) >>= fun p =>
        queryAdv (.inr (.deliverServerMsg r p.1)) >>= fun _ =>
          corruptServerRoundLoop P κ sk (rem + 1) p.2) st)) = _
    rw [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_sample,
      Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map, ProbComp.eval_bind,
      PMF.map_bind]
    congr 1; funext ⟨ms, ss'⟩
    simp only [Function.comp_def]
    rw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_corruptRouter_real_net]
    simp only [plainVOPRFOnNet, hpend, ↓reduceIte, hκ, hlt, ProbComp.eval_bind,
      PMF.map_bind, PMF.bind_bind]
    congr 1; funext ⟨_, cs1⟩; congr 1; funext ⟨mc', cs2⟩
    change ((PMF.map (fun (x : PlainVOPRFNetR Param Key MsgC MsgS ×
        PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState) =>
        (Sum.inr x.1, x.2)) (PMF.pure _)).bind _) = _
    rw [PMF.pure_map]
    have hpb : ∀ (a : RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS) ×
        M.State) (f : _ → PMF (Bool × M.State)), (PMF.pure a).bind f = f a :=
      fun a f => PMF.pure_bind a f
    refine (hpb (Sum.inr (.ack true), { s with
      secParam := κ, pendingClient := some (r + 1, cs2), cMsg := some (r + 1, mc') }) _).trans ?_
    exact (closeEval_real_roundLoop P κ sk (rem + 1) (r + 1) mc' cs2 ss' { s with
      secParam := κ, pendingClient := some (r + 1, cs2), cMsg := some (r + 1, mc') }
      rfl rfl rfl (by omega) (Nat.succ_pos _))

private theorem closeEval_real_evalLoop {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (p : Param) (sk : Sk) (pk : Key) :
    ∀ (targets : List (List Bool × ℕ))
      (s : PlainVOPRFState Param Key Sk MsgC MsgS P.ClientState P.ServerState),
      s.secParam = κ → s.clientCorrupt = false → s.clientPK = some (p, pk) →
      s.pendingClient = none →
      (Machine.closeEval
        ((corruptRouter {0} (P.toProtocol κ {0})).runFrom
          (corruptServerEvalLoop P κ sk targets) s)).map Prod.fst =
        (P.multiEvalLoop κ p sk pk targets).eval
  | [], s, _, _, _, _ => by
    let M := corruptRouter ({0} : Finset (Fin 2)) (P.toProtocol κ ({0} : Finset (Fin 2)))
    let st : M.State := s
    change (Machine.closeEval (M.runFrom (pure true) st)).map Prod.fst = PMF.pure true
    rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  | (x, y) :: rest, s, hκ, hcc, hpk, hpend => by
    let M := corruptRouter ({0} : Finset (Fin 2)) (P.toProtocol κ ({0} : Finset (Fin 2)))
    let st : M.State := s
    change (Machine.closeEval
      (M.runFrom (corruptServerEvalLoop P κ sk ((x, y) :: rest)) st)).map Prod.fst = _
    dsimp only [corruptServerEvalLoop, PlainVOPRFProtocol.multiEvalLoop]
    rw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_corruptRouter_real_party1]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [plainVOPRFOnInput, h10, ↓reduceIte, hcc, Bool.false_eq_true, hpend, hpk, hκ,
      ProbComp.eval_bind, ProbComp.eval_pure]
    change PMF.map Prod.fst
      (((P.initClient κ p pk x).eval.bind fun cs0 =>
        (P.clientMsg κ 0 cs0).eval.bind fun ⟨mc, cs1⟩ =>
          PMF.pure ((none : Option (VOPRFOutput Param Key)),
            ({ s with
              secParam := κ, clientPK := some (p, pk), clientCorrupt := false
              pendingClient := some (0, cs1), cMsg := some (0, mc), ready := none } :
              M.State))).bind fun a => _) = _
    simp only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
    congr 1; funext cs0; congr 1; funext ⟨mc, cs1⟩
    let st1 : M.State := { s with
      secParam := κ, clientPK := some (p, pk), clientCorrupt := false
      pendingClient := some (0, cs1), cMsg := some (0, mc), ready := none }
    change PMF.map Prod.fst (Machine.closeEval (M.runFrom _ st1)) = _
    rw [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_sample,
      Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map, PMF.map_bind]
    congr 1; funext ss0; simp only [Function.comp_def]
    rw [Machine.runFrom_bind, Machine.closeEval_bind]
    have hrl := closeEval_real_roundLoop P κ sk (P.extraRounds + 1) 0 mc cs1 ss0 st1
      rfl rfl rfl (by omega) (Nat.succ_pos _)
    rw [show Machine.closeEval (M.runFrom (corruptServerRoundLoop P κ sk (P.extraRounds + 1) ss0)
      st1) = _ from hrl]
    simp only [PMF.map_bind, PMF.bind_map, Function.comp_def, ↓reduceIte]
    congr 1; funext out?
    let st2 : M.State := { s with
      secParam := κ, clientPK := some (p, pk), clientCorrupt := false
      pendingClient := none, cMsg := none, ready := out? }
    change PMF.map Prod.fst (Machine.closeEval (M.runFrom _ st2)) = _
    rw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_corruptRouter_real_party1]
    simp only [plainVOPRFOnInput, h10, ↓reduceIte, ProbComp.eval_pure]
    have hpb : ∀ (a : Option (VOPRFOutput Param Key) × M.State) (f : _ → PMF (Bool × M.State)),
        (PMF.pure a).bind f = f a := fun a f => PMF.pure_bind a f
    refine (congrArg (PMF.map Prod.fst) (hpb (out?.map .value, st2) _)).trans ?_
    cases out? with
    | none =>
      simp only [Option.map_none, reduceCtorEq, ↓reduceIte, Machine.runFrom_pure,
        Machine.closeEval_pure, PMF.pure_map]; rfl
    | some v =>
      by_cases heq : v = y
      · subst heq; simp only [Option.map_some, ↓reduceIte]
        exact closeEval_real_evalLoop P κ p sk pk rest st2 rfl rfl rfl rfl
      · simp only [Option.map_some, Option.some.injEq, heq, ↓reduceIte, Machine.runFrom_pure,
          Machine.closeEval_pure, PMF.pure_map]; rfl

/-- Exact real-world execution law: running `corruptServerEnv P inputs` against `P.toProtocol`
with `dummyAdversary` at `C = {0}` has the exact same output distribution as `P.multiEvalRun`. -/
theorem eval_exec_real_corruptServerEnv {Param Key Sk MsgC MsgS : Type}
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
  have hinit : M.init.eval = (P.keygen κ).eval.map fun ⟨p, sk, pk⟩ => ({
      secParam := κ, param := p, sk := sk, pk := pk, serverCorrupt := true, clientCorrupt := false
    } : M.State) := by
    dsimp only [M, corruptRouter, PlainVOPRFProtocol.toProtocol]; rw [ProbComp.eval_bind]
    exact PMF.ext fun _ => by simp [PMF.map_apply, PMF.bind_apply, ProbComp.eval_pure]
  rw [hinit, PMF.bind_map]
  simp only [Machine.closeEval_map, Machine.runFrom_bind, Machine.closeEval_bind,
    PMF.map_bind, Machine.runFrom_sample, Machine.closeEval_sample, ProbComp.eval_bind,
    Function.comp_def, PMF.bind_map]
  refine (PMF.bind_comm (P.keygen κ).eval (P.keygen κ).eval _).trans ?_
  congr 1; funext ⟨p, sk, pk⟩
  rw [PMF.bind_comm]
  congr 1; funext targets
  refine (congrArg ((P.keygen κ).eval.bind) (funext fun ⟨p0, sk0, pk0⟩ => ?_)).trans
    (PMF.bind_const _ _)
  have hstep := closeEval_corruptRouter_real_net P κ (.publishPK p pk) {
    secParam := κ, param := p0, sk := sk0, pk := pk0, serverCorrupt := true, clientCorrupt := false
  }
  simp only [plainVOPRFOnNet, Option.isNone_none, ↓reduceIte, ProbComp.eval_pure,
    PMF.pure_map] at hstep
  rw [hstep, PMF.pure_bind]; exact closeEval_real_evalLoop P κ p sk pk targets _ rfl rfl rfl rfl

/-- Real-world success probability of `corruptServerEnv P inputs` equals `P.multiAcceptProb`. -/
theorem succProbability_exec_real_corruptServerEnv {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (inputs : List (List Bool)) (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec P.toProtocol (dummyAdversary 2 _ _) {0} (corruptServerEnv P inputs) κ z).eval =
      P.multiAcceptProb κ inputs := by
  rw [eval_exec_real_corruptServerEnv, PlainVOPRFProtocol.multiAcceptProb]

end Cslib.Crypto.Protocols.UC.VOPRF

end
