/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.APAKE
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Plain-Model Two-Party aPAKE Protocols, Spy Machines, and Attack Environments

Defines the plain-model two-party aPAKE protocol class (`PlainAPAKEProtocol`) with independent
local server (`0`) and client (`1`) machines and no shared setup (no CRS, no random oracle, no
shared secret state), interactive network schedules (`PlainAPAKESched`), honest server acceptance
probabilities (`serverAcceptProb`, `avgServerAcceptProb`), the two impossibility environments
(`corruptClientEnv` at `C = {1}` and `corruptServerEnv` at any `C` with `1 notin C`), the
password-independent deterministic spy machines (`fapakeSpyMachine` and `fapakeClientSpyMachine`),
pointwise and polynomial call budgets, and the perfectly complete cleartext witness
(`cleartextAPAKE`, `cleartextSched`).

All definitions and results in this module are original library infrastructure supporting
`CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE` and
`CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.TypedPush` (no external theorem is claimed).

## Scope and model boundary

* `PlainAPAKEProtocol` captures arbitrary multi-round, randomized, interactive two-party protocols
  over an adversary-controlled network with strictly isolated local server and client states and no
  shared setup (`ProbComp` initializers and handlers only).
* Completeness (`serverAcceptProb`, `avgServerAcceptProb`) is measured for the `storePwdFile` +
  `serverSession` + `clientSession` flow of `fapake`, checking that server `0` outputs some
  `APAKEOutput.key _` when driven by `sched`.
* All budgets are call counts (`OracleComp.IsQueryBounded` for total calls and
  `ProbOracleComp.IsQueryBounded` for external queries); local computation is unbounded.

## Main definitions

* `Cslib.Crypto.Protocols.UC.APAKE.PlainAPAKEState`,
  `Cslib.Crypto.Protocols.UC.APAKE.PlainAPAKEProtocol`,
  `Cslib.Crypto.Protocols.UC.APAKE.PlainAPAKEProtocol.toProtocol`: plain-model two-party aPAKE
  protocol with independent server and client local machines.
* `Cslib.Crypto.Protocols.UC.APAKE.plainNetSpec`,
  `Cslib.Crypto.Protocols.UC.APAKE.PlainAPAKESched`,
  `Cslib.Crypto.Protocols.UC.APAKE.PlainAPAKESim`: interactive network schedule and dummy-adversary
  simulator type for plain-model aPAKE.
* `Cslib.Crypto.Protocols.UC.APAKE.honestServerEnv`,
  `Cslib.Crypto.Protocols.UC.APAKE.honestServerDictEnv`,
  `Cslib.Crypto.Protocols.UC.APAKE.serverAcceptProb`,
  `Cslib.Crypto.Protocols.UC.APAKE.avgServerAcceptProb`: honest server acceptance experiment and
  dictionary-averaged acceptance probability.
* `Cslib.Crypto.Protocols.UC.APAKE.FapakeSpyState`,
  `Cslib.Crypto.Protocols.UC.APAKE.fapakeSpyMachine`,
  `Cslib.Crypto.Protocols.UC.APAKE.spySim`,
  `Cslib.Crypto.Protocols.UC.APAKE.FapakeClientSpyState`,
  `Cslib.Crypto.Protocols.UC.APAKE.fapakeClientSpyMachine`: password-independent deterministic spy
  machines for `C = {1}` and `1 notin C`.
* `Cslib.Crypto.Protocols.UC.APAKE.corruptClientEnv`,
  `Cslib.Crypto.Protocols.UC.APAKE.corruptServerEnv`: corrupted-client (`C = {1}`) and
  corrupted-server / honest-client (`1 notin C`) impossibility environments.
* `Cslib.Crypto.Protocols.UC.APAKE.cleartextAPAKE`,
  `Cslib.Crypto.Protocols.UC.APAKE.cleartextSched`: closed perfectly complete plain-model witness.

## Main results

* `Cslib.Crypto.Protocols.UC.APAKE.fapakeSpyMachine_isBounded`,
  `Cslib.Crypto.Protocols.UC.APAKE.fapakeClientSpyMachine_isBounded`,
  `Cslib.Crypto.Protocols.UC.APAKE.spySim_isBounded`: zero-call bounds for the spy machines and
  budget preservation for `spySim`.
* `Cslib.Crypto.Protocols.UC.APAKE.isQueryBounded_corruptClientEnv`,
  `Cslib.Crypto.Protocols.UC.APAKE.isQueryBounded_corruptServerEnv`,
  `Cslib.Crypto.Protocols.UC.APAKE.corruptClientEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.APAKE.corruptServerEnv_polyBounded`: total call budgets.
* `Cslib.Crypto.Protocols.UC.APAKE.isCostBounded_corruptClientEnv_steps`,
  `Cslib.Crypto.Protocols.UC.APAKE.isCostBounded_corruptServerEnv_steps`,
  `Cslib.Crypto.Protocols.UC.APAKE.isExtQueryBounded_corruptClientEnv`,
  `Cslib.Crypto.Protocols.UC.APAKE.isExtQueryBounded_corruptServerEnv`: weighted scheduler-step and
  external-query budgets for `UC.TypedPush`.
* `Cslib.Crypto.Protocols.UC.APAKE.cleartextAPAKE_serverAcceptProb`,
  `Cslib.Crypto.Protocols.UC.APAKE.cleartextAPAKE_avgServerAcceptProb`: exact completeness `1` of
  the closed plain-model witness.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution context only.
* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]:
  plain-model UC impossibility background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.APAKE

open Polynomial
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open scoped NNReal

/-! ### Plain-model two-party aPAKE protocols -/

/-- State of a plain-model two-party aPAKE protocol, separating server (`0`) and client (`1`)
local states. -/
@[ext] structure PlainAPAKEState (ServerState ClientState : Type) : Type where
  /-- Server (`0 : Fin 2`) local state. -/
  server : ServerState
  /-- Client (`1 : Fin 2`) local state. -/
  client : ClientState
  deriving DecidableEq, Repr

/-- Plain-model two-party aPAKE protocol with independent local server (`0`) and client (`1`)
machines and no shared setup (no CRS, no random oracle, no shared secret state). -/
structure PlainAPAKEProtocol (Key NetQ0 NetR0 NetQ1 NetR1 : Type) : Type 1 where
  /-- Server (`0`) private state type. -/
  ServerState : Type
  /-- Client (`1`) private state type. -/
  ClientState : Type
  /-- Independent server initial-state sampler. -/
  initServer : ℕ → ProbComp ServerState
  /-- Independent client initial-state sampler. -/
  initClient : ℕ → ProbComp ClientState
  /-- Server party-input handler. -/
  serverInput : ℕ → APAKEInput → StateT ServerState ProbComp (Option (APAKEOutput Key))
  /-- Server network-query handler. -/
  serverNet : ℕ → NetQ0 → StateT ServerState ProbComp NetR0
  /-- Client party-input handler. -/
  clientInput : ℕ → APAKEInput → StateT ClientState ProbComp (Option (APAKEOutput Key))
  /-- Client network-query handler. -/
  clientNet : ℕ → NetQ1 → StateT ClientState ProbComp NetR1

/-- Network-port specification of a plain-model two-party protocol: `.inl q0` queries server `0`
and `.inr q1` queries client `1`, with `Option` replies absorbing malformed simulator replies. -/
abbrev plainNetSpec (NetQ0 NetR0 NetQ1 NetR1 : Type) : NetQ0 ⊕ NetQ1 → Type :=
  netSpec NetQ0 (Option NetR0) ⊕ₒ netSpec NetQ1 (Option NetR1)

/-- Interactive network schedule driving server (`NetQ0`) and client (`NetQ1`) network queries. -/
abbrev PlainAPAKESched (NetQ0 NetR0 NetQ1 NetR1 : Type) : Type :=
  ℕ → ProbOracleComp (plainNetSpec NetQ0 NetR0 NetQ1 NetR1) PUnit

/-- Routed network query type of a plain-model aPAKE protocol behind `corruptRouter`. -/
abbrev PlainAPAKERoutedQ (NetQ0 NetQ1 : Type) : Type :=
  RoutedNetQ 2 APAKEInput (NetQ0 ⊕ NetQ1)

/-- Routed network reply type of a plain-model aPAKE protocol behind `corruptRouter`. -/
abbrev PlainAPAKERoutedR (Key NetR0 NetR1 : Type) : Type :=
  RoutedNetR (APAKEOutput Key) (NetR0 ⊕ NetR1)

/-- Simulator type for `fapake` against the dummy adversary of a plain-model aPAKE protocol. -/
abbrev PlainAPAKESim (Key NetQ0 NetR0 NetQ1 NetR1 : Type) : Type 1 :=
  ExecAdversary 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR
    (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)

/-- Compile a `PlainAPAKEProtocol` into a static `UC.Protocol` with isolated server and client
states and no shared setup. -/
@[expose] def PlainAPAKEProtocol.toProtocol {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) :
    Protocol 2 APAKEInput (APAKEOutput Key) (NetQ0 ⊕ NetQ1) (NetR0 ⊕ NetR1) :=
  fun κ _ => {
    State := PlainAPAKEState P.ServerState P.ClientState
    init := do
      let s0 ← P.initServer κ
      let s1 ← P.initClient κ
      return { server := s0, client := s1 }
    handle
      | .inl (i, x) => fun st =>
        if i = 0 then do
          let res ← ProbOracleComp.sample ((P.serverInput κ x).run st.server)
          return (res.1, { st with server := res.2 })
        else do
          let res ← ProbOracleComp.sample ((P.clientInput κ x).run st.client)
          return (res.1, { st with client := res.2 })
      | .inr (.inl q0) => fun st => do
        let res ← ProbOracleComp.sample ((P.serverNet κ q0).run st.server)
        return (.inl res.1, { st with server := res.2 })
      | .inr (.inr q1) => fun st => do
        let res ← ProbOracleComp.sample ((P.clientNet κ q1).run st.client)
        return (.inr res.1, { st with client := res.2 })
  }

/-- Whether a polled `APAKEOutput` delivers a confirmed session key (`some (.key _)`). -/
@[expose] def isKeyOutput {Key : Type} : Option (APAKEOutput Key) → Bool
  | some (.key _) => true
  | _ => false

/-- Extract a server network reply `NetR0` from a routed adversary reply (`none` if malformed). -/
@[expose] def extractServerNetR {Key NetR0 NetR1 : Type} :
    PlainAPAKERoutedR Key NetR0 NetR1 → Option NetR0
  | .inr (.inl r0) => some r0
  | _ => none

/-- Extract a client network reply `NetR1` from a routed adversary reply (`none` if malformed). -/
@[expose] def extractClientNetR {Key NetR0 NetR1 : Type} :
    PlainAPAKERoutedR Key NetR0 NetR1 → Option NetR1
  | .inr (.inr r1) => some r1
  | _ => none

/-! ### Honest server acceptance experiment -/

/-- Interpret a network schedule directly against the adversary port of an execution. -/
@[expose] def runSchedOnAdv {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (prog : ProbOracleComp (plainNetSpec NetQ0 NetR0 NetQ1 NetR1) PUnit) :
    ProbOracleComp
      (execSpec 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) PUnit :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
      fun q =>
        match q with
        | .inl q0 => extractServerNetR <$> queryAdv (.inr (.inl q0))
        | .inr q1 => extractClientNetR <$> queryAdv (.inr (.inr q1)))
    prog

/-- Fixed-password honest-run environment for server `0` and client `1` driven by `sched`. -/
@[expose] def honestServerEnv {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (pw : List Bool) :
    Environment 2 APAKEInput (APAKEOutput Key)
      (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1) :=
  fun κ _ => do
    let _ ← queryParty 0 (.storePwdFile uid pw)
    let _ ← queryParty 0 (.serverSession sid uid)
    let _ ← queryParty 1 (.clientSession sid uid pw)
    let _ ← runSchedOnAdv (Key := Key) (sched κ)
    let out ← queryParty 0 (.poll sid)
    return isKeyOutput out

/-- Dictionary-averaged honest-run environment drawing `idx` uniformly from `Fin (n + 1)`. -/
@[expose] def honestServerDictEnv {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool) :
    Environment 2 APAKEInput (APAKEOutput Key)
      (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1) :=
  fun κ z => do
    let idx ← ProbOracleComp.sample (ProbComp.unifFin n)
    honestServerEnv sched uid sid (pwd idx) κ z

/-- Honest server acceptance probability of `P` under `sched` on `(uid, sid, pw)` at `C = empty`. -/
@[expose] noncomputable def serverAcceptProb {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (κ : ℕ) (uid : APAKEUserId) (sid : PAKESessionId) (pw : List Bool) : ℝ≥0 :=
  Game.succProbability
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (honestServerEnv sched uid sid pw) κ []).eval

/-- Dictionary-averaged honest server acceptance probability of `P` under `sched` on
`pwd : Fin (n + 1) -> List Bool` at `C = empty`. -/
@[expose] noncomputable def avgServerAcceptProb {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (κ : ℕ) (uid : APAKEUserId) (sid : PAKESessionId)
    {n : ℕ} (pwd : Fin (n + 1) → List Bool) : ℝ≥0 :=
  Game.succProbability
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (honestServerDictEnv sched uid sid pwd) κ []).eval

/-! ### Password-independent deterministic spy machines -/

/-- State of the `C = {1}` deterministic spy machine tracking `fapake` with dummy password `[]`
and latching the simulator's first online `testPwd` guess against `(0, sid)`. -/
structure FapakeSpyState (Key : Type) : Type where
  /-- Mirrored `fapake` state with dummy password `[]` for `uid`. -/
  apake : APAKEState Key
  /-- Write-once record of the first `pwGuess` tested against fresh uncompleted `(0, sid)`. -/
  firstGuess : Option (List Bool) := none
  deriving DecidableEq, Repr

/-- Initial state of `fapakeSpyMachine` after `storePwdFile uid []` and `serverSession sid uid`
under `C = {1}`. -/
@[expose] def fapakeSpyInit (Key : Type) (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) :
    FapakeSpyState Key :=
  { apake :=
      { secParam := κ
        serverCorrupt := false
        clientCorrupt := true
        files := [(uid, { password := [], compromised := false })]
        pendingRegs := []
        sessions := [({ party := 0, sid := sid }, { uid := uid, password := none })] }
    firstGuess := none }

/-- Pure deterministic transition of `fapakeSpyMachine` on a routed network query under `C = {1}`.
Never reads any secret password and never invokes `sampleKey`. -/
@[expose] def fapakeSpyStep {Key : Type} (sid : PAKESessionId)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ Key)) (st : FapakeSpyState Key) :
    RoutedNetR (APAKEOutput Key) APAKEBackR × FapakeSpyState Key :=
  match q with
  | .inl _ => (.inl none, st)
  | .inr bq =>
    match bq with
    | .listFiles => (.inr (.fileList st.apake.fileViews), st)
    | .listPendingRegs => (.inr (.pendingRegList st.apake.pendingRegViews), st)
    | .listSessions => (.inr (.sessionList st.apake.sessionViews), st)
    | .readFile u =>
      (.inr (.fileStatus ((st.apake.getFile u).map APAKEFileRecord.compromised)), st)
    | .readPendingReg u =>
      (.inr (.pendingRegStatus ((st.apake.getPendingReg u).map APAKEPendingReg.delivered)), st)
    | .deliverRegister _ => (.inr (.regDelivered false), st)
    | .readSession s' p => (.inr (.sessionView (st.apake.getView p s')), st)
    | .stealPwdFile _ => (.inr (.fileStatus none), st)
    | .offlineTestPwd _ _ => (.inr (.testResult false), st)
    | .impersonate _ _ => (.inr (.testResult false), st)
    | .testPwd s' p pwG =>
      if p = 0 ∧ s' = sid then
        match st.apake.getRecord 0 sid with
        | some rec =>
          if rec.status == .fresh && rec.outcome.isNone then
            let rec' := { rec with status := .interrupted }
            (.inr (.testResult false),
              { apake := st.apake.setRecord 0 sid rec'
                firstGuess := st.firstGuess.or (some pwG) })
          else (.inr (.testResult false), st)
        | none => (.inr (.testResult false), st)
      else (.inr (.testResult false), st)
    | .abort s' p =>
      match st.apake.getRecord p s' with
      | some rec =>
        if rec.outcome.isNone then
          let rec' := { rec with outcome := some .abort }
          (.inr (.keyDelivered (some rec'.toView)),
            { st with apake := st.apake.setRecord p s' rec' })
        else (.inr (.keyDelivered (some rec.toView)), st)
      | none => (.inr (.keyDelivered none), st)
    | .newKey s' p _ =>
      match st.apake.getRecord p s' with
      | none => (.inr (.keyDelivered none), st)
      | some rec =>
        if rec.outcome.isSome then (.inr (.keyDelivered (some rec.toView)), st)
        else
          let rec' := { rec with outcome := some .abort }
          (.inr (.keyDelivered (some rec'.toView)),
            { st with apake := st.apake.setRecord p s' rec' })

/-- Password-independent deterministic spy machine for `C = {1}` (`IsBounded 0`). -/
@[expose] def fapakeSpyMachine (Key : Type) (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) :
    Machine OracleSpec.empty
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
        (RoutedNetR (APAKEOutput Key) APAKEBackR)) where
  State := FapakeSpyState Key
  init := pure (fapakeSpyInit Key uid sid κ)
  handle q st := pure (fapakeSpyStep sid q st)

/-- `fapakeSpyMachine` makes zero oracle calls at initialization and on every activation. -/
theorem fapakeSpyMachine_isBounded (Key : Type) (uid : APAKEUserId) (sid : PAKESessionId)
    (κ : ℕ) : (fapakeSpyMachine Key uid sid κ).IsBounded 0 :=
  ⟨.pure _ 0, fun _ _ => .pure _ 0⟩

/-- Closed simulator machine obtained by running `S1` (at `C = {1}`) over `fapakeSpyMachine`. -/
@[expose] def spySim {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) :
    Machine OracleSpec.empty
      (netSpec (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) :=
  (S₁ κ {1}).comp (fapakeSpyMachine Key uid sid κ)

/-- Read the latched `firstGuess` out of a `spySim` state without raw nested projections. -/
@[expose] def spySimFirstGuess {Key S : Type} : S × FapakeSpyState Key → Option (List Bool)
  | (_, spy) => spy.firstGuess

/-- Running a `tS`-bounded simulator `S1` over the zero-call `fapakeSpyMachine` stays `tS`-bounded.
-/
theorem spySim_isBounded {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1}
    {uid : APAKEUserId} {sid : PAKESessionId} {κ tS : ℕ}
    (hS : (S₁ κ {1}).IsBounded tS) :
    (spySim S₁ uid sid κ).IsBounded tS := by
  refine ⟨?_, fun q st => ?_⟩
  · change (pure (fapakeSpyInit Key uid sid κ) >>= fun sP =>
      (S₁ κ {1}).init >>= fun sA => pure (sA, sP)).IsQueryBounded tS
    simpa only [pure_bind] using hS.1.bind_pure
  · change OracleComp.IsQueryBounded (Equiv.prodAssoc _ _ _ <$>
      (fapakeSpyMachine Key uid sid κ).runFrom (((S₁ κ {1}).handle q).run st.1) st.2) tS
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    refine OracleComp.IsCostBounded.run_interpret (fun u s => ?_) (hS.2 q st.1) st.2
    rcases u with m | rq
    · dsimp only [Machine.handler, OracleComp.sumHandler, StateT.lift, StateT.run]
      exact (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query m)).bind_pure
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

/-- State of the `1 notin C` deterministic client-spy machine mirroring `fapake` with empty files,
dummy client password `some []`, and latching `S0`'s first `testPwd` guess against `(1, sid)`. -/
structure FapakeClientSpyState (Key : Type) : Type where
  /-- Mirrored `fapake` state with dummy client password `some []`. -/
  apake : APAKEState Key
  /-- Write-once record of the first `pwGuess` tested against fresh uncompleted `(1, sid)`. -/
  simGuess : Option (List Bool) := none
  deriving DecidableEq, Repr

/-- Initial state of `fapakeClientSpyMachine` after `clientSession sid uid []` under `C`
(`1 notin C`). -/
@[expose] def fapakeClientSpyInit (Key : Type) (C : Finset (Fin 2))
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) : FapakeClientSpyState Key :=
  { apake :=
      { secParam := κ
        serverCorrupt := decide ((0 : Fin 2) ∈ C)
        clientCorrupt := false
        files := []
        pendingRegs := []
        sessions := [({ party := 1, sid := sid }, { uid := uid, password := some [] })] }
    simGuess := none }

/-- Pure deterministic transition of `fapakeClientSpyMachine` on a routed network query when
`1 notin C` and no file is registered. Never reads any secret password or invokes `sampleKey`. -/
@[expose] def fapakeClientSpyStep {Key : Type} (sid : PAKESessionId)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ Key)) (st : FapakeClientSpyState Key) :
    RoutedNetR (APAKEOutput Key) APAKEBackR × FapakeClientSpyState Key :=
  match q with
  | .inl _ => (.inl none, st)
  | .inr bq =>
    match bq with
    | .listFiles => (.inr (.fileList st.apake.fileViews), st)
    | .listPendingRegs => (.inr (.pendingRegList st.apake.pendingRegViews), st)
    | .listSessions => (.inr (.sessionList st.apake.sessionViews), st)
    | .readFile u =>
      (.inr (.fileStatus ((st.apake.getFile u).map APAKEFileRecord.compromised)), st)
    | .readPendingReg u =>
      (.inr (.pendingRegStatus ((st.apake.getPendingReg u).map APAKEPendingReg.delivered)), st)
    | .deliverRegister _ => (.inr (.regDelivered false), st)
    | .readSession s' p => (.inr (.sessionView (st.apake.getView p s')), st)
    | .stealPwdFile _ => (.inr (.fileStatus none), st)
    | .offlineTestPwd _ _ => (.inr (.testResult false), st)
    | .impersonate _ _ => (.inr (.testResult false), st)
    | .testPwd s' p pwG =>
      if p = 1 ∧ s' = sid then
        match st.apake.getRecord 1 sid with
        | some rec =>
          if rec.status == .fresh && rec.outcome.isNone then
            let rec' := { rec with status := .interrupted }
            (.inr (.testResult false),
              { apake := st.apake.setRecord 1 sid rec'
                simGuess := st.simGuess.or (some pwG) })
          else (.inr (.testResult false), st)
        | none => (.inr (.testResult false), st)
      else (.inr (.testResult false), st)
    | .abort s' p =>
      match st.apake.getRecord p s' with
      | some rec =>
        if rec.outcome.isNone then
          let rec' := { rec with outcome := some .abort }
          (.inr (.keyDelivered (some rec'.toView)),
            { st with apake := st.apake.setRecord p s' rec' })
        else (.inr (.keyDelivered (some rec.toView)), st)
      | none => (.inr (.keyDelivered none), st)
    | .newKey s' p _ =>
      match st.apake.getRecord p s' with
      | none => (.inr (.keyDelivered none), st)
      | some rec =>
        if rec.outcome.isSome then (.inr (.keyDelivered (some rec.toView)), st)
        else
          let rec' := { rec with outcome := some .abort }
          (.inr (.keyDelivered (some rec'.toView)),
            { st with apake := st.apake.setRecord p s' rec' })

/-- Password-independent deterministic client-spy machine for `1 notin C` (`IsBounded 0`). -/
@[expose] def fapakeClientSpyMachine (Key : Type) (C : Finset (Fin 2))
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) :
    Machine OracleSpec.empty
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
        (RoutedNetR (APAKEOutput Key) APAKEBackR)) where
  State := FapakeClientSpyState Key
  init := pure (fapakeClientSpyInit Key C uid sid κ)
  handle q st := pure (fapakeClientSpyStep sid q st)

/-- `fapakeClientSpyMachine` makes zero oracle calls at initialization and on every activation. -/
theorem fapakeClientSpyMachine_isBounded (Key : Type) (C : Finset (Fin 2))
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) :
    (fapakeClientSpyMachine Key C uid sid κ).IsBounded 0 :=
  ⟨.pure _ 0, fun _ _ => .pure _ 0⟩

/-! ### Impossibility environments (`corruptClientEnv` and `corruptServerEnv`) -/

/-- Run `sched` with server queries routed to `queryAdv` and client queries answered internally by
`P.clientNet`. -/
@[expose] def runSchedWithLocalClient {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ)
    (prog : ProbOracleComp (plainNetSpec NetQ0 NetR0 NetQ1 NetR1) PUnit)
    (sC : P.ClientState) :
    ProbOracleComp
      (execSpec 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1))
      (PUnit × P.ClientState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      fun q =>
        match q with
        | .inl q0 => StateT.lift (extractServerNetR <$> queryAdv (.inr (.inl q0)))
        | .inr q1 => fun s => do
          let res ← ProbOracleComp.sample ((P.clientNet κ q1).run s)
          return (some res.1, res.2))
    prog).run sC

/-- Fixed-password corrupted-client environment (`C = {1}`): provisions honest server `0` with
`(uid, pw)`, runs `P`'s honest client locally, relays server messages through the adversary, and
checks whether server `0` outputs a confirmed key. -/
@[expose] def corruptClientEnvFixed {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (pw : List Bool) :
    Environment 2 APAKEInput (APAKEOutput Key)
      (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1) :=
  fun κ _ => do
    let _ ← queryParty 0 (.storePwdFile uid pw)
    let _ ← queryParty 0 (.serverSession sid uid)
    let sC0 ← ProbOracleComp.sample (P.initClient κ)
    let cInit ← ProbOracleComp.sample ((P.clientInput κ (.clientSession sid uid pw)).run sC0)
    let _ ← runSchedWithLocalClient P κ (sched κ) cInit.2
    let out ← queryParty 0 (.poll sid)
    return isKeyOutput out

/-- Dictionary-averaged corrupted-client environment (`C = {1}`) drawing `idx` uniformly from
`Fin (n + 1)`. -/
@[expose] def corruptClientEnv {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool) :
    Environment 2 APAKEInput (APAKEOutput Key)
      (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1) :=
  fun κ z => do
    let idx ← ProbOracleComp.sample (ProbComp.unifFin n)
    corruptClientEnvFixed P sched uid sid (pwd idx) κ z

/-- Password-independent body of `corruptServerEnv`: initializes `spySim S1`, runs `sched` with
server queries routed to `spySim S1` and client queries routed to `queryAdv`, and returns the
latched `firstGuess`. -/
@[expose] def corruptServerBody {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) :
    ProbOracleComp
      (execSpec 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1))
      (Option (List Bool)) := do
  let sim0 ← ProbOracleComp.sample (spySim S₁ uid sid κ).init
  let runRes ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      fun q =>
        match q with
        | .inl q0 => fun st => do
          let res ← ProbOracleComp.sample
            (Machine.closeProgram (((spySim S₁ uid sid κ).handle (.inr (.inl q0))).run st))
          return (extractServerNetR res.1, res.2)
        | .inr q1 => StateT.lift (extractClientNetR <$> queryAdv (.inr (.inr q1))))
    (sched κ)).run sim0
  return spySimFirstGuess runRes.2

/-- Fixed-password corrupted-server / honest-client extraction environment (`1 notin C`): starts
honest client `1` on `(sid, uid, pw)` without registering `uid`, runs `corruptServerBody`, and
outputs `true` iff `S1`'s latched first `testPwd` guess equals `pw`. -/
@[expose] def corruptServerEnvFixed {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (pw : List Bool) :
    Environment 2 APAKEInput (APAKEOutput Key)
      (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1) :=
  fun κ _ => do
    let _ ← queryParty 1 (.clientSession sid uid pw)
    let guess ← corruptServerBody S₁ sched uid sid κ
    return decide (guess = some pw)

/-- Dictionary-averaged corrupted-server / honest-client extraction environment (`1 notin C`)
drawing `idx` uniformly from `Fin (n + 1)`. -/
@[expose] def corruptServerEnv {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool) :
    Environment 2 APAKEInput (APAKEOutput Key)
      (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1) :=
  fun κ z => do
    let idx ← ProbOracleComp.sample (ProbComp.unifFin n)
    corruptServerEnvFixed S₁ sched uid sid (pwd idx) κ z

/-! ### Call budgets and weighted scheduler-step costs -/

/-- Cost function on `plainNetSpec` charging `1` per server network query and `0` otherwise. -/
@[expose] def schedServerCost (NetQ0 NetQ1 : Type) : ℕ ⊕ (NetQ0 ⊕ NetQ1) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))

/-- Cost function on `plainNetSpec` charging `1` per client network query and `0` otherwise. -/
@[expose] def schedClientCost (NetQ0 NetQ1 : Type) : ℕ ⊕ (NetQ0 ⊕ NetQ1) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))

private theorem isQueryBounded_sample_prob {Query : Type} {spec : Query → Type} {α : Type}
    {p : ProbComp α} {n : ℕ} (hp : OracleComp.IsQueryBounded p n) :
    OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := spec) p) n :=
  Machine.isQueryBounded_sample hp

private theorem isQueryBounded_runSchedWithLocalClient {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1} {κ bNet bSched : ℕ}
    (hNet : ∀ q1 s, OracleComp.IsQueryBounded ((P.clientNet κ q1).run s) bNet)
    {prog : ProbOracleComp (plainNetSpec NetQ0 NetR0 NetQ1 NetR1) PUnit}
    (hSched : OracleComp.IsQueryBounded prog bSched) (sC : P.ClientState) :
    OracleComp.IsQueryBounded (runSchedWithLocalClient P κ prog sC) (bSched * (bNet + 1)) := by
  have hscaled : OracleComp.IsCostBounded (fun _ => bNet + 1) prog (bSched * (bNet + 1)) :=
    hSched.mul_of_le (c := bNet + 1) fun _ => by simp
  refine OracleComp.IsCostBounded.run_interpret (fun u s => ?_) hscaled sC
  rcases u with m | q
  · dsimp only [OracleComp.sumHandler, StateT.lift, StateT.run]
    exact ((isQueryBounded_sample_prob (OracleComp.IsCostBounded.query m)).bind_pure).mono
      (by omega)
  · rcases q with q0 | q1
    · dsimp only [OracleComp.sumHandler, StateT.lift, StateT.run]
      exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (spec := probOracleSpec
          (execSpec 2 APAKEInput (APAKEOutput Key)
            (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)))
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl q0)))))).bind_pure).mono (by omega)
    · dsimp only [OracleComp.sumHandler, StateT.run]
      exact ((isQueryBounded_sample_prob (hNet q1 s)).bind_pure).mono (by omega)

/-- Pointwise total call budget of `corruptClientEnv`. -/
theorem isQueryBounded_corruptClientEnv {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    {uid : APAKEUserId} {sid : PAKESessionId} {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    {κ bInit bIn bNet bSched : ℕ}
    (hInit : OracleComp.IsQueryBounded (P.initClient κ) bInit)
    (hIn : ∀ x s, OracleComp.IsQueryBounded ((P.clientInput κ x).run s) bIn)
    (hNet : ∀ q1 s, OracleComp.IsQueryBounded ((P.clientNet κ q1).run s) bNet)
    (hSched : OracleComp.IsQueryBounded (sched κ) bSched) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptClientEnv P sched uid sid pwd κ z)
      (bInit + bIn + bSched * (bNet + 1) + 4) := by
  have h1 : OracleComp.IsQueryBounded (corruptClientEnv P sched uid sid pwd κ z)
      (1 + (1 + (1 + (bInit + (bIn + (bSched * (bNet + 1) + 1)))))) := by
    unfold corruptClientEnv corruptClientEnvFixed
    refine (isQueryBounded_sample_prob (OracleComp.IsCostBounded.query n)).bind fun _ => ?_
    refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
    refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
    refine (isQueryBounded_sample_prob hInit).bind fun _ => ?_
    refine (isQueryBounded_sample_prob (hIn _ _)).bind fun cInit => ?_
    refine (isQueryBounded_runSchedWithLocalClient hNet hSched cInit.2).bind fun _ => ?_
    exact (OracleComp.IsCostBounded.query _).bind_pure
  exact h1.mono (by omega)

/-- Polynomial call budget of `corruptClientEnv`. -/
theorem corruptClientEnv_polyBounded {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    {uid : APAKEUserId} {sid : PAKESessionId} {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    {pInit pIn pNet pSched : Polynomial ℕ}
    (hInit : ∀ κ, OracleComp.IsQueryBounded (P.initClient κ) (pInit.eval κ))
    (hIn : ∀ κ x s, OracleComp.IsQueryBounded ((P.clientInput κ x).run s) (pIn.eval κ))
    (hNet : ∀ κ q1 s, OracleComp.IsQueryBounded ((P.clientNet κ q1).run s) (pNet.eval κ))
    (hSched : ∀ κ, OracleComp.IsQueryBounded (sched κ) (pSched.eval κ)) :
    (corruptClientEnv P sched uid sid pwd).PolyBounded
      (pInit + pIn + pSched * (pNet + 1) + 4) := by
  intro κ z
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat] using
    isQueryBounded_corruptClientEnv (hInit κ) (hIn κ) (hNet κ) (hSched κ) z

/-- Pointwise total call budget of `corruptServerEnv`. -/
theorem isQueryBounded_corruptServerEnv {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    {uid : APAKEUserId} {sid : PAKESessionId} {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    {κ tS bSched : ℕ}
    (hS : (S₁ κ {1}).IsBounded tS)
    (hSched : OracleComp.IsQueryBounded (sched κ) bSched) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptServerEnv S₁ sched uid sid pwd κ z)
      (tS + bSched * (tS + 1) + 2) := by
  have hSpy := spySim_isBounded (uid := uid) (sid := sid) hS
  have hbody : OracleComp.IsQueryBounded (corruptServerBody S₁ sched uid sid κ)
      (tS + bSched * (tS + 1)) := by
    unfold corruptServerBody
    refine (isQueryBounded_sample_prob hSpy.1).bind fun sim0 => ?_
    have hscaled : OracleComp.IsCostBounded (fun _ => tS + 1) (sched κ) (bSched * (tS + 1)) :=
      hSched.mul_of_le (c := tS + 1) fun _ => by simp
    refine (OracleComp.IsCostBounded.run_interpret (fun u st => ?_) hscaled sim0).bind_pure
    rcases u with m | q
    · dsimp only [OracleComp.sumHandler, StateT.lift, StateT.run]
      exact ((isQueryBounded_sample_prob (OracleComp.IsCostBounded.query m)).bind_pure).mono
        (by omega)
    · rcases q with q0 | q1
      · dsimp only [OracleComp.sumHandler, StateT.run]
        exact ((isQueryBounded_sample_prob
          (Machine.isQueryBounded_closeProgram (hSpy.2 (.inr (.inl q0)) st))).bind_pure).mono
            (by omega)
      · dsimp only [OracleComp.sumHandler, StateT.lift, StateT.run]
        exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query (spec := probOracleSpec
            (execSpec 2 APAKEInput (APAKEOutput Key)
              (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)))
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr q1)))))).bind_pure).mono (by omega)
  have h1 : OracleComp.IsQueryBounded (corruptServerEnv S₁ sched uid sid pwd κ z)
      (1 + (1 + (tS + bSched * (tS + 1)))) := by
    unfold corruptServerEnv corruptServerEnvFixed
    refine (isQueryBounded_sample_prob (OracleComp.IsCostBounded.query n)).bind fun _ => ?_
    refine (OracleComp.IsCostBounded.query _).bind fun _ => hbody.bind_pure
  exact h1.mono (by omega)

/-- Polynomial call budget of `corruptServerEnv`. -/
theorem corruptServerEnv_polyBounded {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    {uid : APAKEUserId} {sid : PAKESessionId} {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    {pS pSched : Polynomial ℕ}
    (hS : ∀ κ, (S₁ κ {1}).IsBounded (pS.eval κ))
    (hSched : ∀ κ, OracleComp.IsQueryBounded (sched κ) (pSched.eval κ)) :
    (corruptServerEnv S₁ sched uid sid pwd).PolyBounded
      (pS + pSched * (pS + 1) + 2) := by
  intro κ z
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat] using
    isQueryBounded_corruptServerEnv (hS κ) (hSched κ) z

/-- Weighted scheduler-step cost of `corruptClientEnv`: charges `0` per private sample, `cP` per
party query (`3` total), and `cA` per server network query (at most `b0` total). -/
theorem isCostBounded_corruptClientEnv_steps {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool)
    {κ b0 : ℕ} (h0 : OracleComp.IsCostBounded (schedServerCost NetQ0 NetQ1) (sched κ) b0)
    (cP cA : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => cP) (fun _ => cA)))
      (corruptClientEnv P sched uid sid pwd κ z) (3 * cP + b0 * cA) := by
  let cost := Sum.elim (fun _ : ℕ => 0) (Sum.elim
    (fun _ : Fin 2 × APAKEInput => cP) (fun _ : PlainAPAKERoutedQ NetQ0 NetQ1 => cA))
  have hsched : OracleComp.IsCostBounded (fun u => schedServerCost NetQ0 NetQ1 u * cA)
      (sched κ) (b0 * cA) := h0.mul_of_le (c := cA) fun _ => le_rfl
  have hrun : ∀ sC, OracleComp.IsCostBounded cost
      (runSchedWithLocalClient P κ (sched κ) sC) (b0 * cA) := fun sC => by
    refine OracleComp.IsCostBounded.run_interpret (fun u s => ?_) hsched sC
    rcases u with m | q
    · dsimp only [OracleComp.sumHandler, StateT.lift, StateT.run, schedServerCost, Sum.elim_inl]
      simpa only [Nat.zero_mul] using (ProbOracleComp.isCostBounded_sample _ _).bind_pure
    · rcases q with q0 | q1
      · dsimp only [OracleComp.sumHandler, StateT.lift, StateT.run, schedServerCost, Sum.elim_inr,
          Sum.elim_inl, queryAdv, ProbOracleComp.query]
        simpa only [cost, Sum.elim_inr, Nat.one_mul] using
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            (OracleComp.IsCostBounded.query (cost := cost)
              (Sum.inr (Sum.inr (Sum.inr (Sum.inl q0)))))).bind_pure
      · dsimp only [OracleComp.sumHandler, StateT.run, schedServerCost, Sum.elim_inr]
        simpa only [Nat.zero_mul] using (ProbOracleComp.isCostBounded_sample _ _).bind_pure
  have h1 : OracleComp.IsCostBounded cost (corruptClientEnv P sched uid sid pwd κ z)
      (cP + (cP + (b0 * cA + cP))) := by
    unfold corruptClientEnv corruptClientEnvFixed
    refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    refine (OracleComp.IsCostBounded.query (cost := cost) _).bind fun _ => ?_
    refine (OracleComp.IsCostBounded.query (cost := cost) _).bind fun _ => ?_
    refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    refine ProbOracleComp.isCostBounded_sample_bind fun cInit => ?_
    refine (hrun cInit.2).bind fun _ => ?_
    exact (OracleComp.IsCostBounded.query (cost := cost) _).bind_pure
  exact h1.mono (by omega)

/-- External-query budget of `corruptClientEnv` (`b0 + 3` external queries). -/
theorem isExtQueryBounded_corruptClientEnv {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool)
    {κ b0 : ℕ} (h0 : OracleComp.IsCostBounded (schedServerCost NetQ0 NetQ1) (sched κ) b0)
    (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptClientEnv P sched uid sid pwd κ z) (b0 + 3) := by
  have h := isCostBounded_corruptClientEnv_steps P uid sid pwd h0 1 1 z
  refine (h.of_le fun u => ?_).mono (by omega)
  rcases u with _ | (_ | _) <;> exact le_rfl

/-- Weighted scheduler-step cost of `corruptServerEnv`: charges `0` per private sample, `cP` per
party query (`1` total), and `cA` per client network query (at most `b1` total). -/
theorem isCostBounded_corruptServerEnv_steps {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool)
    {κ b1 : ℕ} (h1 : OracleComp.IsCostBounded (schedClientCost NetQ0 NetQ1) (sched κ) b1)
    (cP cA : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => cP) (fun _ => cA)))
      (corruptServerEnv S₁ sched uid sid pwd κ z) (cP + b1 * cA) := by
  let cost := Sum.elim (fun _ : ℕ => 0) (Sum.elim
    (fun _ : Fin 2 × APAKEInput => cP) (fun _ : PlainAPAKERoutedQ NetQ0 NetQ1 => cA))
  have hsched : OracleComp.IsCostBounded (fun u => schedClientCost NetQ0 NetQ1 u * cA)
      (sched κ) (b1 * cA) := h1.mul_of_le (c := cA) fun _ => le_rfl
  have hbody : OracleComp.IsCostBounded cost (corruptServerBody S₁ sched uid sid κ) (b1 * cA) := by
    unfold corruptServerBody
    refine ProbOracleComp.isCostBounded_sample_bind fun sim0 => ?_
    refine (OracleComp.IsCostBounded.run_interpret (fun u st => ?_) hsched sim0).bind_pure
    rcases u with m | q
    · dsimp only [OracleComp.sumHandler, StateT.lift, StateT.run, schedClientCost, Sum.elim_inl]
      simpa only [Nat.zero_mul] using (ProbOracleComp.isCostBounded_sample _ _).bind_pure
    · rcases q with q0 | q1
      · dsimp only [OracleComp.sumHandler, StateT.run, schedClientCost, Sum.elim_inr, Sum.elim_inl]
        simpa only [Nat.zero_mul] using (ProbOracleComp.isCostBounded_sample _ _).bind_pure
      · dsimp only [OracleComp.sumHandler, StateT.lift, StateT.run, schedClientCost, Sum.elim_inr,
          queryAdv, ProbOracleComp.query]
        simpa only [cost, Sum.elim_inr, Nat.one_mul] using
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            (OracleComp.IsCostBounded.query (cost := cost)
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr q1)))))).bind_pure
  unfold corruptServerEnv corruptServerEnvFixed
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  exact (OracleComp.IsCostBounded.query (cost := cost) _).bind fun _ => hbody.bind_pure

/-- External-query budget of `corruptServerEnv` (`b1 + 1` external queries). -/
theorem isExtQueryBounded_corruptServerEnv {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool)
    {κ b1 : ℕ} (h1 : OracleComp.IsCostBounded (schedClientCost NetQ0 NetQ1) (sched κ) b1)
    (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptServerEnv S₁ sched uid sid pwd κ z) (b1 + 1) := by
  have h := isCostBounded_corruptServerEnv_steps S₁ uid sid pwd h1 1 1 z
  refine (h.of_le fun u => ?_).mono (by omega)
  rcases u with _ | (_ | _) <;> exact le_rfl

/-! ### Closed perfectly complete plain-model witness (`cleartextAPAKE`) -/

/-- Local state of the cleartext witness server (`0`). -/
structure CleartextServerState : Type where
  /-- Registered `(uid, password)` table. -/
  files : List (APAKEUserId × List Bool) := []
  /-- Opened `(sid, uid)` sessions. -/
  sessions : List (PAKESessionId × APAKEUserId) := []
  /-- Completed `(sid, outcome)` entries. -/
  outcomes : List (PAKESessionId × APAKEOutput (List Bool)) := []
  deriving DecidableEq, Repr

/-- Local state of the cleartext witness client (`1`). -/
structure CleartextClientState : Type where
  /-- Opened `(sid, password)` sessions. -/
  sessions : List (PAKESessionId × List Bool) := []
  deriving DecidableEq, Repr

/-- Closed plain-model cleartext aPAKE witness: client sends its raw password over the network,
and server outputs `key (List.replicate k false)` iff it matches the registered password. -/
@[expose] def cleartextAPAKE :
    PlainAPAKEProtocol (List Bool) (PAKESessionId × List Bool) PUnit
      PAKESessionId (Option (List Bool)) where
  ServerState := CleartextServerState
  ClientState := CleartextClientState
  initServer _ := pure {}
  initClient _ := pure {}
  serverInput _ x st :=
    match x with
    | .storePwdFile uid pw => pure (none, { st with files := (uid, pw) :: st.files })
    | .serverSession sid uid => pure (none, { st with sessions := (sid, uid) :: st.sessions })
    | .poll sid => pure (st.outcomes.lookup sid, st)
    | _ => pure (none, st)
  serverNet κ q st :=
    match q with
    | (sid, pwClient) =>
      match st.sessions.lookup sid with
      | some uid =>
        match st.files.lookup uid with
        | some pw =>
          let out : APAKEOutput (List Bool) :=
            if pwClient == pw then .key (List.replicate κ false) else .abort
          pure (PUnit.unit, { st with outcomes := (sid, out) :: st.outcomes })
        | none => pure (PUnit.unit, st)
      | none => pure (PUnit.unit, st)
  clientInput _ x st :=
    match x with
    | .clientSession sid _ pw => pure (none, { st with sessions := (sid, pw) :: st.sessions })
    | _ => pure (none, st)
  clientNet _ sid st := pure (st.sessions.lookup sid, st)

/-- Two-query honest network schedule for `cleartextAPAKE`: reads client's password on `sid` and
delivers it to the server. -/
@[expose] def cleartextSched (sid : PAKESessionId) :
    PlainAPAKESched (PAKESessionId × List Bool) PUnit PAKESessionId (Option (List Bool)) :=
  fun _ => do
    let m ← ProbOracleComp.query
      (spec := plainNetSpec (PAKESessionId × List Bool) PUnit PAKESessionId (Option (List Bool)))
      (.inr sid)
    let _ ← ProbOracleComp.query
      (spec := plainNetSpec (PAKESessionId × List Bool) PUnit PAKESessionId (Option (List Bool)))
      (.inl (sid, m.join.getD []))
    return PUnit.unit

/-- `cleartextSched` makes `2` total calls, `1` server query, and `1` client query. -/
theorem cleartextSched_budgets (sid : PAKESessionId) (κ : ℕ) :
    OracleComp.IsQueryBounded (cleartextSched sid κ) 2 ∧
    OracleComp.IsCostBounded (schedServerCost (PAKESessionId × List Bool) PAKESessionId)
      (cleartextSched sid κ) 1 ∧
    OracleComp.IsCostBounded (schedClientCost (PAKESessionId × List Bool) PAKESessionId)
      (cleartextSched sid κ) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cleartextSched ProbOracleComp.query
    have h := (OracleComp.IsCostBounded.query (cost := fun _ => 1)
      (spec := probOracleSpec
        (plainNetSpec (PAKESessionId × List Bool) PUnit PAKESessionId (Option (List Bool))))
      (Sum.inr (Sum.inr sid))).bind fun m =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (spec := probOracleSpec
          (plainNetSpec (PAKESessionId × List Bool) PUnit PAKESessionId (Option (List Bool))))
        (Sum.inr (Sum.inl (sid, m.join.getD [])))).bind_pure (f := fun _ => PUnit.unit)
    exact h
  · unfold cleartextSched ProbOracleComp.query
    have h := (OracleComp.IsCostBounded.query
      (cost := schedServerCost (PAKESessionId × List Bool) PAKESessionId)
      (spec := probOracleSpec
        (plainNetSpec (PAKESessionId × List Bool) PUnit PAKESessionId (Option (List Bool))))
      (Sum.inr (Sum.inr sid))).bind fun m =>
      (OracleComp.IsCostBounded.query
        (cost := schedServerCost (PAKESessionId × List Bool) PAKESessionId)
        (spec := probOracleSpec
          (plainNetSpec (PAKESessionId × List Bool) PUnit PAKESessionId (Option (List Bool))))
        (Sum.inr (Sum.inl (sid, m.join.getD [])))).bind_pure (f := fun _ => PUnit.unit)
    exact h.mono (by simp [schedServerCost])
  · unfold cleartextSched ProbOracleComp.query
    have h := (OracleComp.IsCostBounded.query
      (cost := schedClientCost (PAKESessionId × List Bool) PAKESessionId)
      (spec := probOracleSpec
        (plainNetSpec (PAKESessionId × List Bool) PUnit PAKESessionId (Option (List Bool))))
      (Sum.inr (Sum.inr sid))).bind fun m =>
      (OracleComp.IsCostBounded.query
        (cost := schedClientCost (PAKESessionId × List Bool) PAKESessionId)
        (spec := probOracleSpec
          (plainNetSpec (PAKESessionId × List Bool) PUnit PAKESessionId (Option (List Bool))))
        (Sum.inr (Sum.inl (sid, m.join.getD [])))).bind_pure (f := fun _ => PUnit.unit)
    exact h.mono (by simp [schedClientCost])

private theorem eval_exec_cleartext_honest (κ : ℕ) (uid : APAKEUserId) (sid : PAKESessionId)
    (pw : List Bool) (z : List Bool) :
    (exec cleartextAPAKE.toProtocol (dummyAdversary 2 _ _) ∅
      (honestServerEnv (cleartextSched sid) uid sid pw) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  dsimp only [honestServerEnv, runSchedOnAdv, cleartextSched]
  let s₀ : (corruptRouter ∅ (cleartextAPAKE.toProtocol κ ∅)).State :=
    PlainAPAKEState.mk ({} : CleartextServerState) ({} : CleartextClientState)
  have hinit : ((corruptRouter ∅ (cleartextAPAKE.toProtocol κ ∅)).init).eval = PMF.pure s₀ := by
    simp [s₀, corruptRouter, PlainAPAKEProtocol.toProtocol, cleartextAPAKE]
  rw [Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
    ProbComp.eval_bind, hinit, PMF.pure_bind]
  simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query, OracleComp.interpret_pure,
    queryParty, queryAdv, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    Machine.runFrom_map, corruptRouter_handle_inl_of_notMem, corruptRouter_handle_inr_inr,
    Finset.notMem_empty, not_false_eq_true]
  uc_norm [PlainAPAKEProtocol.toProtocol, cleartextAPAKE, s₀, extractServerNetR,
    extractClientNetR, isKeyOutput]
  simp only [StateT.run]
  uc_norm
  have hcp : ∀ {α : Type} (x : α), (Machine.closeProgram (pure x)).eval = PMF.pure x :=
    fun _ => rfl
  erw [hcp, PMF.pure_bind, hcp, PMF.pure_bind, hcp, PMF.pure_bind]
  simp only [List.lookup, beq_self_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
  erw [hcp, PMF.pure_bind]
  simp

/-- `cleartextAPAKE` has exact honest server acceptance probability `1` on every `(uid, sid, pw)`.
-/
theorem cleartextAPAKE_serverAcceptProb (κ : ℕ) (uid : APAKEUserId) (sid : PAKESessionId)
    (pw : List Bool) :
    serverAcceptProb cleartextAPAKE (cleartextSched sid) κ uid sid pw = 1 := by
  rw [serverAcceptProb, eval_exec_cleartext_honest, Game.succProbability_pure_true]

/-- `cleartextAPAKE` has exact dictionary-averaged acceptance probability `1` on every
dictionary. -/
theorem cleartextAPAKE_avgServerAcceptProb (κ : ℕ) (uid : APAKEUserId) (sid : PAKESessionId)
    {n : ℕ} (pwd : Fin (n + 1) → List Bool) :
    avgServerAcceptProb cleartextAPAKE (cleartextSched sid) κ uid sid pwd = 1 := by
  rw [avgServerAcceptProb, exec_dummyAdversary]
  have heval :
      ((corruptRouter ∅ (cleartextAPAKE.toProtocol κ ∅)).run
        (honestServerDictEnv (cleartextSched sid) uid sid pwd κ [])).eval = PMF.pure true := by
    let s₀ : (corruptRouter ∅ (cleartextAPAKE.toProtocol κ ∅)).State :=
      ({ server := {}, client := {} } :
        PlainAPAKEState CleartextServerState CleartextClientState)
    have hinit : ((corruptRouter ∅ (cleartextAPAKE.toProtocol κ ∅)).init).eval = PMF.pure s₀ := by
      simp [s₀, corruptRouter, PlainAPAKEProtocol.toProtocol, cleartextAPAKE]
    have hall : ∀ idx : Fin (n + 1),
        (Prod.fst <$> Machine.closeProgram
          ((corruptRouter ∅ (cleartextAPAKE.toProtocol κ ∅)).runFrom
            (honestServerEnv (cleartextSched sid) uid sid (pwd idx) κ []) s₀)).eval =
        PMF.pure true := by
      intro idx
      have h := eval_exec_cleartext_honest κ uid sid (pwd idx) []
      rw [exec_dummyAdversary, Machine.run, Machine.link, Machine.closeProgram_bind,
        Machine.closeProgram_sample, ProbComp.eval_bind, hinit, PMF.pure_bind] at h
      simpa only [Machine.closeProgram_map] using h
    rw [Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
      ProbComp.eval_bind, hinit, PMF.pure_bind]
    simp only [honestServerDictEnv, Machine.runFrom_bind, Machine.runFrom_sample,
      bind_map_left, map_bind, Machine.closeProgram_bind, Machine.closeProgram_sample,
      Machine.closeProgram_map, ProbComp.eval_bind, hall, PMF.bind_const]
  rw [heval, Game.succProbability_pure_true]

end Cslib.Crypto.Protocols.UC.APAKE
