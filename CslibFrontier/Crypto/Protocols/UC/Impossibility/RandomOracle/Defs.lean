/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Definitions for Plain-Model Unauthenticated-Network Random-Oracle Impossibility

This module defines the plain-model two-party unauthenticated-network random-oracle protocol
interface `PlainROProtocol`, its UC wrapper `PlainROProtocol.toProtocol` (independent per-party
initialization, `O(1)` pair state `S0 x S1` without closure chaining, empty initial network state,
honest party outputs never overwritten), direct and network schedule runners (`runDirectSched`,
`runHonestSched`, `runVirtual1Sched`, `runVirtual0Sched`), marginal output samplers and agreement
games (`party0Out`, `party1Out`, `honestAgreeGame`, `splitAgreeGame`, `splitDisagreeGame`),
distinguishing environments (`honestROEnv`, `splitViewROEnv`, `predictROEnv`), and call/query
budgets supporting `CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.RandomOracle`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.RO.PlainROProtocol`, `PlainRONetQ`, `RORelayDir`: plain-model
  unauthenticated-network two-party RO protocol interface, network queries, and relay directions.
* `Cslib.Crypto.Protocols.UC.RO.PlainROProtocol.toProtocol`: UC protocol wrapper with independent
  per-party initialization and `O(1)` pair state.
* `Cslib.Crypto.Protocols.UC.RO.runDirectSched`, `runHonestSched`, `runVirtual1Sched`,
  `runVirtual0Sched`: direct, passive-relay, and split-network virtual-peer schedule runners.
* `Cslib.Crypto.Protocols.UC.RO.PlainROProtocol.party0Out`, `PlainROProtocol.party1Out`,
  `PlainROProtocol.honestAgreeGame`, `PlainROProtocol.honestAgreeProb`,
  `PlainROProtocol.splitAgreeGame`, `PlainROProtocol.splitAgreeProb`,
  `PlainROProtocol.splitDisagreeGame`, `PlainROProtocol.splitDisagreeProb`: marginal output
  samplers and honest/split-view consistency games and probabilities.
* `Cslib.Crypto.Protocols.UC.RO.honestROEnv`, `splitViewROEnv`, `predictROEnv`: passive honest
  environment, network-partition split-view environment, and local-simulation unpredictability
  environment at `C = empty`.

## Main results

* `Cslib.Crypto.Protocols.UC.RO.PlainROProtocol.toProtocol_isBounded`,
  `PlainROProtocol.toProtocol_polyBounded`: per-activation and polynomial protocol call budgets.
* `Cslib.Crypto.Protocols.UC.RO.isExtQueryBounded_honestROEnv`,
  `isExtQueryBounded_splitViewROEnv`, `isExtQueryBounded_predictROEnv`: external query budgets
  for the three environments (independent of internal coin counts of `P`).
* `Cslib.Crypto.Protocols.UC.RO.isQueryBounded_splitViewROEnv`,
  `isQueryBounded_predictROEnv`, `isQueryBounded_splitViewROEnv_nil`,
  `isQueryBounded_predictROEnv_nil`: total call budgets (private samples plus external queries)
  for `splitViewROEnv` and `predictROEnv` (general and empty-schedule specializations).
-/

namespace Cslib.Crypto.Protocols.UC.RO

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Plain-model two-party unauthenticated-network RO protocol -/

/-- Plain-model two-party random-oracle protocol over an unauthenticated point-to-point network,
with independent per-party initializers `init0`, `init1` and no shared setup. -/
public structure PlainROProtocol (Query Value S0 S1 Msg : Type) : Type where
  /-- Independent initialization sampler for party `0`. -/
  init0 : ℕ → ProbComp S0
  /-- Independent initialization sampler for party `1`. -/
  init1 : ℕ → ProbComp S1
  /-- Party-port query transition of party `0`. -/
  onInput0 : ℕ → Query → S0 → ProbComp (Option Value × S0)
  /-- Party-port query transition of party `1`. -/
  onInput1 : ℕ → Query → S1 → ProbComp (Option Value × S1)
  /-- Outgoing network-message step of party `0`. -/
  send0 : ℕ → S0 → ProbComp (Option Msg × S0)
  /-- Incoming network-message step of party `0`. -/
  recv0 : ℕ → Msg → S0 → ProbComp S0
  /-- Outgoing network-message step of party `1`. -/
  send1 : ℕ → S1 → ProbComp (Option Msg × S1)
  /-- Incoming network-message step of party `1`. -/
  recv1 : ℕ → Msg → S1 → ProbComp S1

/-- Unauthenticated point-to-point network queries for `PlainROProtocol`: the adversary may pull
outgoing messages from either party and deliver arbitrary messages to either party. -/
public inductive PlainRONetQ (Msg : Type) : Type
  | step0To1
  | deliverTo1 (msg : Msg)
  | step1To0
  | deliverTo0 (msg : Msg)
  deriving DecidableEq, Repr

/-- A single message-relay direction between party `0` and party `1`. -/
public inductive RORelayDir : Type
  | toParty1
  | toParty0
  deriving DecidableEq, Repr

/-- UC protocol wrapper for `P : PlainROProtocol Query Value S0 S1 Msg` over an unauthenticated
network with independent per-party initialization, `O(1)` pair state `S0 x S1`, and empty initial
network state. Party inputs delegate directly to `P.onInput0` / `P.onInput1` without overwriting
honest outputs. -/
@[expose] public def PlainROProtocol.toProtocol {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) :
    Protocol 2 Query Value (PlainRONetQ Msg) (Option Msg) :=
  fun κ _ =>
    { State := S0 × S1
      init := do
        let s0 ← P.init0 κ
        let s1 ← P.init1 κ
        pure (s0, s1)
      handle := fun q st =>
        match q with
        | .inl (i, x) =>
          if i = 0 then
            ProbOracleComp.sample do
              let (o, s0') ← P.onInput0 κ x st.1
              pure (o, (s0', st.2))
          else
            ProbOracleComp.sample do
              let (o, s1') ← P.onInput1 κ x st.2
              pure (o, (st.1, s1'))
        | .inr nq =>
          match nq with
          | .step0To1 =>
            ProbOracleComp.sample do
              let (m?, s0') ← P.send0 κ st.1
              pure (m?, (s0', st.2))
          | .deliverTo1 m =>
            ProbOracleComp.sample do
              let s1' ← P.recv1 κ m st.2
              pure (none, (st.1, s1'))
          | .step1To0 =>
            ProbOracleComp.sample do
              let (m?, s1') ← P.send1 κ st.2
              pure (m?, (st.1, s1'))
          | .deliverTo0 m =>
            ProbOracleComp.sample do
              let s0' ← P.recv0 κ m st.1
              pure (none, (s0', st.2)) }

/-! ### Protocol call budgets -/

/-- Per-activation call budget for `PlainROProtocol.toProtocol` from pointwise `ProbComp` call
budgets on the initializer and transition samplers. -/
public theorem PlainROProtocol.toProtocol_isBounded {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) (C : Finset (Fin 2)) {t0 t1 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ x s, (P.onInput0 κ x s).IsQueryBounded tStep)
    (hIn1 : ∀ x s, (P.onInput1 κ x s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep) :
    (P.toProtocol κ C).IsBounded (max (t0 + t1) tStep) := by
  refine ⟨?_, fun q st => ?_⟩
  · exact ((h0.bind fun s0 =>
      h1.bind fun s1 => OracleComp.IsCostBounded.pure (s0, s1) 0).mono (by omega))
  · rcases q with ⟨i, x⟩ | nq
    · by_cases hi : i = 0
      · simp only [PlainROProtocol.toProtocol, hi, ↓reduceIte]
        exact (Machine.isQueryBounded_sample (hIn0 x st.1).bind_pure).mono (le_max_right _ _)
      · simp only [PlainROProtocol.toProtocol, hi, ↓reduceIte]
        exact (Machine.isQueryBounded_sample (hIn1 x st.2).bind_pure).mono (le_max_right _ _)
    · cases nq with
      | step0To1 =>
        exact (Machine.isQueryBounded_sample (hS0 st.1).bind_pure).mono (le_max_right _ _)
      | deliverTo1 m =>
        exact (Machine.isQueryBounded_sample (hR1 m st.2).bind_pure).mono (le_max_right _ _)
      | step1To0 =>
        exact (Machine.isQueryBounded_sample (hS1 st.2).bind_pure).mono (le_max_right _ _)
      | deliverTo0 m =>
        exact (Machine.isQueryBounded_sample (hR0 m st.1).bind_pure).mono (le_max_right _ _)

/-- Polynomial call budget for `PlainROProtocol.toProtocol` from polynomial `ProbComp` call budgets
on the initializer and transition samplers. -/
public theorem PlainROProtocol.toProtocol_polyBounded {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (p0 p1 pStep : Polynomial ℕ)
    (h0 : ∀ κ, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (h1 : ∀ κ, (P.init1 κ).IsQueryBounded (p1.eval κ))
    (hIn0 : ∀ κ x s, (P.onInput0 κ x s).IsQueryBounded (pStep.eval κ))
    (hIn1 : ∀ κ x s, (P.onInput1 κ x s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ κ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ κ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hS1 : ∀ κ s, (P.send1 κ s).IsQueryBounded (pStep.eval κ))
    (hR1 : ∀ κ m s, (P.recv1 κ m s).IsQueryBounded (pStep.eval κ)) :
    P.toProtocol.PolyBounded (p0 + p1 + pStep) := fun κ C =>
  (P.toProtocol_isBounded κ C (h0 κ) (h1 κ) (hIn0 κ) (hIn1 κ)
    (hS0 κ) (hR0 κ) (hS1 κ) (hR1 κ)).mono <| by
      simp only [Polynomial.eval_add]
      omega

/-! ### Schedule runners, marginal output samplers, and consistency games -/

/-- Execute `sched` directly on local party states `(s0, s1)`. -/
@[expose] public def runDirectSched {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) :
    List RORelayDir → S0 → S1 → ProbComp (S0 × S1)
  | [], s0, s1 => pure (s0, s1)
  | .toParty1 :: rest, s0, s1 => do
    let (m?, s0') ← P.send0 κ s0
    match m? with
    | some m =>
      let s1' ← P.recv1 κ m s1
      runDirectSched P κ rest s0' s1'
    | none => runDirectSched P κ rest s0' s1
  | .toParty0 :: rest, s0, s1 => do
    let (m?, s1') ← P.send1 κ s1
    match m? with
    | some m =>
      let s0' ← P.recv0 κ m s0
      runDirectSched P κ rest s0' s1'
    | none => runDirectSched P κ rest s0 s1'

/-- Marginal output distribution of honest party `0` queried on `q` after running `preSched`. -/
@[expose] public def PlainROProtocol.party0Out {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) (preSched : List RORelayDir)
    (q : Query) : ProbComp (Option Value) := do
  let s0 ← P.init0 κ
  let s1 ← P.init1 κ
  let (s0, _) ← runDirectSched P κ preSched s0 s1
  let (v0?, _) ← P.onInput0 κ q s0
  pure v0?

/-- Marginal output distribution of honest party `1` queried on `q` after running `preSched`,
querying party `0` on `q`, and running `midSched`. -/
@[expose] public def PlainROProtocol.party1Out {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) (preSched midSched : List RORelayDir)
    (q : Query) : ProbComp (Option Value) := do
  let s0 ← P.init0 κ
  let s1 ← P.init1 κ
  let (s0, s1) ← runDirectSched P κ preSched s0 s1
  let (_, s0) ← P.onInput0 κ q s0
  let (_, s1) ← runDirectSched P κ midSched s0 s1
  let (v1?, _) ← P.onInput1 κ q s1
  pure v1?

/-- Honest execution agreement game: initialize parties `0` and `1` independently, run `preSched`,
query party `0` on `q`, run `midSched`, query party `1` on `q`, and accept iff both return the
same `some v`. -/
@[expose] public noncomputable def PlainROProtocol.honestAgreeGame {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List RORelayDir) (q : Query) : Game :=
  ProbComp.eval do
    let s0 ← P.init0 κ
    let s1 ← P.init1 κ
    let (s0, s1) ← runDirectSched P κ preSched s0 s1
    let (v0?, s0) ← P.onInput0 κ q s0
    let (_, s1) ← runDirectSched P κ midSched s0 s1
    let (v1?, _) ← P.onInput1 κ q s1
    pure (decide (v0?.isSome ∧ v0? = v1?))

/-- Honest agreement probability of `P` along `(preSched, midSched)`. -/
@[expose] public noncomputable def PlainROProtocol.honestAgreeProb {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List RORelayDir) (q : Query) : ℝ≥0 :=
  Game.succProbability (P.honestAgreeGame κ preSched midSched q)

/-- Independent split-view agreement game: draw `v0?` from `P.party0Out` and `v1?` independently
from `P.party1Out`, and accept iff both return the same `some v`. -/
@[expose] public noncomputable def PlainROProtocol.splitAgreeGame {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List RORelayDir) (q : Query) : Game :=
  ProbComp.eval do
    let v0? ← P.party0Out κ preSched q
    let v1? ← P.party1Out κ preSched midSched q
    pure (decide (v0?.isSome ∧ v0? = v1?))

/-- Independent split-view agreement probability of `P` along `(preSched, midSched)`. -/
@[expose] public noncomputable def PlainROProtocol.splitAgreeProb {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List RORelayDir) (q : Query) : ℝ≥0 :=
  Game.succProbability (P.splitAgreeGame κ preSched midSched q)

/-- Independent split-view disagreement game: draw `v0?` from `P.party0Out` and `v1?` independently
from `P.party1Out`, and accept iff `v0? = none` or `v0? != v1?` (exact complement of
`splitAgreeGame`). -/
@[expose] public noncomputable def PlainROProtocol.splitDisagreeGame {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List RORelayDir) (q : Query) : Game :=
  ProbComp.eval do
    let v0? ← P.party0Out κ preSched q
    let v1? ← P.party1Out κ preSched midSched q
    pure (decide (v0?.isNone ∨ v0? ≠ v1?))

/-- Independent split-view disagreement probability of `P` along `(preSched, midSched)`. -/
@[expose] public noncomputable def PlainROProtocol.splitDisagreeProb {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List RORelayDir) (q : Query) : ℝ≥0 :=
  Game.succProbability (P.splitDisagreeGame κ preSched midSched q)

/-! ### Network schedule runners and distinguishing environments -/

/-- Passively relay `sched` between honest parties `0` and `1` through the dummy adversary. -/
@[expose] public def runHonestSched (Query Value Msg : Type) :
    List RORelayDir →
      ProbOracleComp (execSpec 2 Query Value (RoutedNetQ 2 Query (PlainRONetQ Msg))
        (RoutedNetR Value (Option Msg))) Unit
  | [] => pure ()
  | .toParty1 :: rest => do
    let r ← queryAdv (.inr .step0To1)
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliverTo1 m))
      runHonestSched Query Value Msg rest
    | _ => runHonestSched Query Value Msg rest
  | .toParty0 :: rest => do
    let r ← queryAdv (.inr .step1To0)
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliverTo0 m))
      runHonestSched Query Value Msg rest
    | _ => runHonestSched Query Value Msg rest

/-- Replay `sched` between real party `0` and a locally simulated virtual party `1` state `s1` via
the unauthenticated network queries `step0To1` and `deliverTo0` (never contacting party `1`). -/
@[expose] public def runVirtual1Sched {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) :
    List RORelayDir → S1 →
      ProbOracleComp (execSpec 2 Query Value (RoutedNetQ 2 Query (PlainRONetQ Msg))
        (RoutedNetR Value (Option Msg))) S1
  | [], s1 => pure s1
  | .toParty1 :: rest, s1 => do
    let r ← queryAdv (.inr .step0To1)
    match r with
    | .inr (some m) =>
      let s1' ← ProbOracleComp.sample (P.recv1 κ m s1)
      runVirtual1Sched P κ rest s1'
    | _ => runVirtual1Sched P κ rest s1
  | .toParty0 :: rest, s1 => do
    let (m?, s1') ← ProbOracleComp.sample (P.send1 κ s1)
    match m? with
    | some m =>
      let _ ← queryAdv (.inr (.deliverTo0 m))
      runVirtual1Sched P κ rest s1'
    | none => runVirtual1Sched P κ rest s1'

/-- Replay `sched` between a locally simulated virtual party `0` state `s0` and real party `1` via
the unauthenticated network queries `step1To0` and `deliverTo1` (never contacting party `0`). -/
@[expose] public def runVirtual0Sched {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) :
    List RORelayDir → S0 →
      ProbOracleComp (execSpec 2 Query Value (RoutedNetQ 2 Query (PlainRONetQ Msg))
        (RoutedNetR Value (Option Msg))) S0
  | [], s0 => pure s0
  | .toParty1 :: rest, s0 => do
    let (m?, s0') ← ProbOracleComp.sample (P.send0 κ s0)
    match m? with
    | some m =>
      let _ ← queryAdv (.inr (.deliverTo1 m))
      runVirtual0Sched P κ rest s0'
    | none => runVirtual0Sched P κ rest s0'
  | .toParty0 :: rest, s0 => do
    let r ← queryAdv (.inr .step1To0)
    match r with
    | .inr (some m) =>
      let s0' ← ProbOracleComp.sample (P.recv0 κ m s0)
      runVirtual0Sched P κ rest s0'
    | _ => runVirtual0Sched P κ rest s0

/-- Passive honest-relay environment at `C = empty`: relays `preSched`, queries party `0` at
`q kappa`, relays `midSched`, queries party `1` at `q kappa`, and checks whether both return the
same `some v`. -/
@[expose] public def honestROEnv (Query Value Msg : Type) [DecidableEq Value]
    (preSched midSched : ℕ → List RORelayDir) (q : ℕ → Query) :
    Environment 2 Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)) :=
  fun κ _ => do
    runHonestSched Query Value Msg (preSched κ)
    let v0? ← queryParty 0 (q κ)
    runHonestSched Query Value Msg (midSched κ)
    let v1? ← queryParty 1 (q κ)
    pure (decide (v0?.isSome ∧ v0? = v1?))

/-- Active network-partition (split-view) environment at `C = empty`: interacts with real party `0`
through a virtual peer `1` along `preSched`, queries party `0` on `q kappa`, then independently
interacts with real party `1` through a virtual peer `0` along `preSched`, local `onInput0`, and
`midSched`, queries party `1` on `q kappa`, and outputs `true` iff `v0? = none` or `v0? != v1?`. -/
@[expose] public def splitViewROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List RORelayDir) (q : ℕ → Query) :
    Environment 2 Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)) :=
  fun κ _ => do
    let s1Virt ← ProbOracleComp.sample (P.init1 κ)
    let _ ← runVirtual1Sched P κ (preSched κ) s1Virt
    let v0? ← queryParty 0 (q κ)
    let s0Virt ← ProbOracleComp.sample (P.init0 κ)
    let s0Virt ← runVirtual0Sched P κ (preSched κ) s0Virt
    let (_, s0Virt) ← ProbOracleComp.sample (P.onInput0 κ (q κ) s0Virt)
    let _ ← runVirtual0Sched P κ (midSched κ) s0Virt
    let v1? ← queryParty 1 (q κ)
    pure (decide (v0?.isNone ∨ v0? ≠ v1?))

/-- Local-simulation unpredictability environment at `C = empty`: locally simulates party `1`'s
honest output `v1Sim?` (without any oracle calls), interacts with real party `0` via virtual
peer `1` along `preSched`, queries party `0` at `q kappa`, and outputs `true` iff both return the
same `some v`. -/
@[expose] public def predictROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List RORelayDir) (q : ℕ → Query) :
    Environment 2 Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)) :=
  fun κ _ => do
    let v1Sim? ← ProbOracleComp.sample (P.party1Out κ (preSched κ) (midSched κ) (q κ))
    let s1Virt ← ProbOracleComp.sample (P.init1 κ)
    let _ ← runVirtual1Sched P κ (preSched κ) s1Virt
    let v0? ← queryParty 0 (q κ)
    pure (decide (v1Sim?.isSome ∧ v0? = v1Sim?))

/-! ### External and total query budgets -/

private theorem extQB_runHonestSched (Query Value Msg : Type) (sched : List RORelayDir) :
    ProbOracleComp.IsQueryBounded (runHonestSched Query Value Msg sched) (2 * sched.length) := by
  induction sched with
  | nil => exact OracleComp.IsCostBounded.pure () 0
  | cons dir rest ih =>
    cases dir <;> dsimp only [runHonestSched, List.length_cons]
    all_goals
      refine (ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length + 1) ?_).mono
        (by omega)
      intro r
      rcases r with _ | (_ | m)
      · exact ih.mono (by omega)
      · exact ih.mono (by omega)
      · exact ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length) (fun _ => ih)

private theorem extQB_runVirtual1Sched {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) (sched : List RORelayDir) (s1 : S1) :
    ProbOracleComp.IsQueryBounded (runVirtual1Sched P κ sched s1) sched.length := by
  induction sched generalizing s1 with
  | nil => exact OracleComp.IsCostBounded.pure s1 0
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      dsimp only [runVirtual1Sched, List.length_cons]
      refine ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih s1
      · exact ih s1
      · exact ProbOracleComp.isCostBounded_sample_bind fun s1' => ih s1'
    | toParty0 =>
      dsimp only [runVirtual1Sched, List.length_cons]
      refine ProbOracleComp.isCostBounded_sample_bind fun ⟨m?, s1'⟩ => ?_
      cases m? with
      | none => exact (ih s1').mono (by omega)
      | some _ =>
        exact ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun _ => ih s1'

private theorem extQB_runVirtual0Sched {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) (sched : List RORelayDir) (s0 : S0) :
    ProbOracleComp.IsQueryBounded (runVirtual0Sched P κ sched s0) sched.length := by
  induction sched generalizing s0 with
  | nil => exact OracleComp.IsCostBounded.pure s0 0
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      dsimp only [runVirtual0Sched, List.length_cons]
      refine ProbOracleComp.isCostBounded_sample_bind fun ⟨m?, s0'⟩ => ?_
      cases m? with
      | none => exact (ih s0').mono (by omega)
      | some _ =>
        exact ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun _ => ih s0'
    | toParty0 =>
      dsimp only [runVirtual0Sched, List.length_cons]
      refine ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih s0
      · exact ih s0
      · exact ProbOracleComp.isCostBounded_sample_bind fun s0' => ih s0'

private theorem totalQB_runDirectSched {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) {tStep : ℕ}
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep)
    (sched : List RORelayDir) (s0 : S0) (s1 : S1) :
    (runDirectSched P κ sched s0 s1).IsQueryBounded (2 * sched.length * tStep) := by
  induction sched generalizing s0 s1 with
  | nil => exact (OracleComp.IsCostBounded.pure (s0, s1) 0).mono (by simp)
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      dsimp only [runDirectSched, List.length_cons]
      have hcont : ∀ p : Option Msg × S0,
          (match p.1 with
            | some m => do
              let s1' ← P.recv1 κ m s1
              runDirectSched P κ rest p.2 s1'
            | none => runDirectSched P κ rest p.2 s1).IsQueryBounded
            (tStep + 2 * rest.length * tStep) := by
        rintro ⟨_ | m, s0'⟩
        · exact (ih s0' s1).mono (by omega)
        · exact (hR1 m s1).bind fun s1' => ih s0' s1'
      exact ((hS0 s0).bind hcont).mono (by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
        omega)
    | toParty0 =>
      dsimp only [runDirectSched, List.length_cons]
      have hcont : ∀ p : Option Msg × S1,
          (match p.1 with
            | some m => do
              let s0' ← P.recv0 κ m s0
              runDirectSched P κ rest s0' p.2
            | none => runDirectSched P κ rest s0 p.2).IsQueryBounded
            (tStep + 2 * rest.length * tStep) := by
        rintro ⟨_ | m, s1'⟩
        · exact (ih s0 s1').mono (by omega)
        · exact (hR0 m s0).bind fun s0' => ih s0' s1'
      exact ((hS1 s1).bind hcont).mono (by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
        omega)

private theorem totalQB_party1Out {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) (preSched midSched : List RORelayDir)
    (q : Query) {t0 t1 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ s, (P.onInput0 κ q s).IsQueryBounded tStep)
    (hIn1 : ∀ s, (P.onInput1 κ q s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep) :
    (P.party1Out κ preSched midSched q).IsQueryBounded
      (t0 + t1 + (2 * preSched.length + 2 * midSched.length + 2) * tStep) := by
  dsimp only [PlainROProtocol.party1Out]
  refine (h0.bind fun s0 =>
    h1.bind fun s1 =>
      (totalQB_runDirectSched P κ hS0 hR0 hS1 hR1 preSched s0 s1).bind fun ⟨s0', s1'⟩ =>
        (hIn0 s0').bind fun ⟨_, s0''⟩ =>
          (totalQB_runDirectSched P κ hS0 hR0 hS1 hR1 midSched s0'' s1').bind fun ⟨_, s1''⟩ =>
            (hIn1 s1'').bind fun ⟨v1?, _⟩ =>
              OracleComp.IsCostBounded.pure v1? 0).mono ?_
  simp only [Nat.add_mul]
  omega

private theorem totalQB_runVirtual1Sched {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) {tStep : ℕ}
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep)
    (sched : List RORelayDir) (s1 : S1) :
    OracleComp.IsQueryBounded (runVirtual1Sched P κ sched s1) (sched.length * (tStep + 1)) := by
  induction sched generalizing s1 with
  | nil => exact (OracleComp.IsCostBounded.pure s1 0).mono (by simp)
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      dsimp only [runVirtual1Sched, List.length_cons]
      have hq : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := Query) (Out := Value)
          (AdvQ := RoutedNetQ 2 Query (PlainRONetQ Msg))
          (AdvR := RoutedNetR Value (Option Msg))
          (Sum.inr PlainRONetQ.step0To1)) 1 :=
        OracleComp.IsCostBounded.query (cost := fun _ => 1) _
      have hcont : ∀ r : RoutedNetR Value (Option Msg),
          OracleComp.IsQueryBounded
            (match r with
              | .inr (some m) => do
                let s1' ← ProbOracleComp.sample (P.recv1 κ m s1)
                runVirtual1Sched P κ rest s1'
              | _ => runVirtual1Sched P κ rest s1)
            (tStep + rest.length * (tStep + 1)) := by
        rintro (_ | (_ | m))
        · exact (ih s1).mono (by omega)
        · exact (ih s1).mono (by omega)
        · exact ((Machine.isQueryBounded_sample (hR1 m s1)).bind fun s1' => ih s1').mono (by omega)
      exact (hq.bind hcont).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)
    | toParty0 =>
      dsimp only [runVirtual1Sched, List.length_cons]
      have hs := Machine.isQueryBounded_sample (I := execSpec 2 Query Value
        (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg))) (hS1 s1)
      have hcont : ∀ p : Option Msg × S1,
          OracleComp.IsQueryBounded
            (match p.1 with
              | some m => do
                let _ ← queryAdv (n := 2) (In := Query) (Out := Value)
                  (AdvQ := RoutedNetQ 2 Query (PlainRONetQ Msg))
                  (AdvR := RoutedNetR Value (Option Msg))
                  (Sum.inr (PlainRONetQ.deliverTo0 m))
                runVirtual1Sched P κ rest p.2
              | none => runVirtual1Sched P κ rest p.2)
            (1 + rest.length * (tStep + 1)) := by
        rintro ⟨_ | m, s1'⟩
        · exact (ih s1').mono (by omega)
        · have hq : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := Query) (Out := Value)
              (AdvQ := RoutedNetQ 2 Query (PlainRONetQ Msg))
              (AdvR := RoutedNetR Value (Option Msg))
              (Sum.inr (PlainRONetQ.deliverTo0 m))) 1 :=
            OracleComp.IsCostBounded.query (cost := fun _ => 1) _
          exact (hq.bind fun _ => ih s1').mono (by omega)
      exact (hs.bind hcont).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)

private theorem totalQB_runVirtual0Sched {Query Value S0 S1 Msg : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) {tStep : ℕ}
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (sched : List RORelayDir) (s0 : S0) :
    OracleComp.IsQueryBounded (runVirtual0Sched P κ sched s0) (sched.length * (tStep + 1)) := by
  induction sched generalizing s0 with
  | nil => exact (OracleComp.IsCostBounded.pure s0 0).mono (by simp)
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      dsimp only [runVirtual0Sched, List.length_cons]
      have hs := Machine.isQueryBounded_sample (I := execSpec 2 Query Value
        (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg))) (hS0 s0)
      have hcont : ∀ p : Option Msg × S0,
          OracleComp.IsQueryBounded
            (match p.1 with
              | some m => do
                let _ ← queryAdv (n := 2) (In := Query) (Out := Value)
                  (AdvQ := RoutedNetQ 2 Query (PlainRONetQ Msg))
                  (AdvR := RoutedNetR Value (Option Msg))
                  (Sum.inr (PlainRONetQ.deliverTo1 m))
                runVirtual0Sched P κ rest p.2
              | none => runVirtual0Sched P κ rest p.2)
            (1 + rest.length * (tStep + 1)) := by
        rintro ⟨_ | m, s0'⟩
        · exact (ih s0').mono (by omega)
        · have hq : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := Query) (Out := Value)
              (AdvQ := RoutedNetQ 2 Query (PlainRONetQ Msg))
              (AdvR := RoutedNetR Value (Option Msg))
              (Sum.inr (PlainRONetQ.deliverTo1 m))) 1 :=
            OracleComp.IsCostBounded.query (cost := fun _ => 1) _
          exact (hq.bind fun _ => ih s0').mono (by omega)
      exact (hs.bind hcont).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)
    | toParty0 =>
      dsimp only [runVirtual0Sched, List.length_cons]
      have hq : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := Query) (Out := Value)
          (AdvQ := RoutedNetQ 2 Query (PlainRONetQ Msg))
          (AdvR := RoutedNetR Value (Option Msg))
          (Sum.inr PlainRONetQ.step1To0)) 1 :=
        OracleComp.IsCostBounded.query (cost := fun _ => 1) _
      have hcont : ∀ r : RoutedNetR Value (Option Msg),
          OracleComp.IsQueryBounded
            (match r with
              | .inr (some m) => do
                let s0' ← ProbOracleComp.sample (P.recv0 κ m s0)
                runVirtual0Sched P κ rest s0'
              | _ => runVirtual0Sched P κ rest s0)
            (tStep + rest.length * (tStep + 1)) := by
        rintro (_ | (_ | m))
        · exact (ih s0).mono (by omega)
        · exact (ih s0).mono (by omega)
        · exact ((Machine.isQueryBounded_sample (hR0 m s0)).bind fun s0' => ih s0').mono (by omega)
      exact (hq.bind hcont).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)

/-- External query budget `2 * (preSched kappa).length + 2 * (midSched kappa).length + 2` for
`honestROEnv`. -/
public theorem isExtQueryBounded_honestROEnv (Query Value Msg : Type) [DecidableEq Value]
    (preSched midSched : ℕ → List RORelayDir) (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (honestROEnv Query Value Msg preSched midSched q κ z)
      (2 * (preSched κ).length + 2 * (midSched κ).length + 2) := by
  dsimp only [honestROEnv]
  have h1 := extQB_runHonestSched Query Value Msg (preSched κ)
  have h2 := extQB_runHonestSched Query Value Msg (midSched κ)
  refine (h1.bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 2 * (midSched κ).length + 1) fun _ =>
      h2.bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- External query budget `2 * (preSched kappa).length + (midSched kappa).length + 2` for
`splitViewROEnv` (independent of `P`'s internal coin counts). -/
public theorem isExtQueryBounded_splitViewROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List RORelayDir) (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (splitViewROEnv P preSched midSched q κ z)
      (2 * (preSched κ).length + (midSched κ).length + 2) := by
  dsimp only [splitViewROEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun s1 => ?_
  refine ((extQB_runVirtual1Sched P κ (preSched κ) s1).bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := (preSched κ).length + (midSched κ).length + 1)
      fun _ => ProbOracleComp.isCostBounded_sample_bind fun s0 =>
        ((extQB_runVirtual0Sched P κ (preSched κ) s0).bind fun s0' =>
          ProbOracleComp.isCostBounded_sample_bind (s := P.onInput0 κ (q κ) s0')
            (n := (midSched κ).length + 1) fun p =>
              ((extQB_runVirtual0Sched P κ (midSched κ) p.2).bind fun _ =>
                ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
                  OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono (by omega)).mono
    (by omega)

/-- External query budget `(preSched kappa).length + 1` for `predictROEnv` (independent of `P`'s
internal coin counts). -/
public theorem isExtQueryBounded_predictROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List RORelayDir) (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (predictROEnv P preSched midSched q κ z)
      ((preSched κ).length + 1) := by
  dsimp only [predictROEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_sample_bind fun s1 => ?_
  refine ((extQB_runVirtual1Sched P κ (preSched κ) s1).bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Total call budget (private samples plus external queries) for `splitViewROEnv`. -/
public theorem isQueryBounded_splitViewROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List RORelayDir) (q : ℕ → Query) (κ : ℕ) (z : List Bool)
    {t0 t1 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ s, (P.onInput0 κ (q κ) s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (splitViewROEnv P preSched midSched q κ z)
      (t0 + t1 + (2 * (preSched κ).length + (midSched κ).length + 1) * (tStep + 1) + 1) := by
  dsimp only [splitViewROEnv]
  have hq0 : OracleComp.IsQueryBounded (queryParty (n := 2) (In := Query) (Out := Value)
      (AdvQ := RoutedNetQ 2 Query (PlainRONetQ Msg)) (AdvR := RoutedNetR Value (Option Msg))
      0 (q κ)) 1 := OracleComp.IsCostBounded.query (cost := fun _ => 1) _
  have hq1 : OracleComp.IsQueryBounded (queryParty (n := 2) (In := Query) (Out := Value)
      (AdvQ := RoutedNetQ 2 Query (PlainRONetQ Msg)) (AdvR := RoutedNetR Value (Option Msg))
      1 (q κ)) 1 := OracleComp.IsCostBounded.query (cost := fun _ => 1) _
  refine ((Machine.isQueryBounded_sample h1).bind fun s1 =>
    (totalQB_runVirtual1Sched P κ hS1 hR1 (preSched κ) s1).bind fun _ =>
      hq0.bind fun _ =>
        (Machine.isQueryBounded_sample h0).bind fun s0 =>
          (totalQB_runVirtual0Sched P κ hS0 hR0 (preSched κ) s0).bind fun s0' =>
            (Machine.isQueryBounded_sample (hIn0 s0')).bind fun ⟨_, s0''⟩ =>
              (totalQB_runVirtual0Sched P κ hS0 hR0 (midSched κ) s0'').bind fun _ =>
                hq1.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  omega

/-- Total call budget (private samples plus external queries) for `predictROEnv`. -/
public theorem isQueryBounded_predictROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List RORelayDir) (q : ℕ → Query) (κ : ℕ) (z : List Bool)
    {t0 t1 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ s, (P.onInput0 κ (q κ) s).IsQueryBounded tStep)
    (hIn1 : ∀ s, (P.onInput1 κ (q κ) s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (predictROEnv P preSched midSched q κ z)
      (t0 + 2 * t1 + (3 * (preSched κ).length + 2 * (midSched κ).length + 2) * tStep +
        (preSched κ).length + 1) := by
  dsimp only [predictROEnv]
  have hp1 := Machine.isQueryBounded_sample (I := execSpec 2 Query Value
    (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)))
    (totalQB_party1Out P κ (preSched κ) (midSched κ) (q κ) h0 h1 hIn0 hIn1 hS0 hR0 hS1 hR1)
  have hq0 : OracleComp.IsQueryBounded (queryParty (n := 2) (In := Query) (Out := Value)
      (AdvQ := RoutedNetQ 2 Query (PlainRONetQ Msg)) (AdvR := RoutedNetR Value (Option Msg))
      0 (q κ)) 1 := OracleComp.IsCostBounded.query (cost := fun _ => 1) _
  refine (hp1.bind fun _ =>
    (Machine.isQueryBounded_sample h1).bind fun s1 =>
      (totalQB_runVirtual1Sched P κ hS1 hR1 (preSched κ) s1).bind fun _ =>
        hq0.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  omega

/-- Empty-schedule total call budget for `splitViewROEnv`, avoiding network-handler bounds. -/
public theorem isQueryBounded_splitViewROEnv_nil {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg) (q : ℕ → Query) (κ : ℕ) (z : List Bool)
    {t0 t1 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ s, (P.onInput0 κ (q κ) s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (splitViewROEnv P (fun _ => []) (fun _ => []) q κ z)
      (t0 + t1 + tStep + 2) := by
  dsimp only [splitViewROEnv, runVirtual1Sched, runVirtual0Sched]
  have hq0 : OracleComp.IsQueryBounded (queryParty (n := 2) (In := Query) (Out := Value)
      (AdvQ := RoutedNetQ 2 Query (PlainRONetQ Msg)) (AdvR := RoutedNetR Value (Option Msg))
      0 (q κ)) 1 := OracleComp.IsCostBounded.query (cost := fun _ => 1) _
  have hq1 : OracleComp.IsQueryBounded (queryParty (n := 2) (In := Query) (Out := Value)
      (AdvQ := RoutedNetQ 2 Query (PlainRONetQ Msg)) (AdvR := RoutedNetR Value (Option Msg))
      1 (q κ)) 1 := OracleComp.IsCostBounded.query (cost := fun _ => 1) _
  refine ((Machine.isQueryBounded_sample h1).bind fun s1 =>
    (OracleComp.IsCostBounded.pure s1 0).bind fun _ =>
      hq0.bind fun _ =>
        (Machine.isQueryBounded_sample h0).bind fun s0 =>
          (OracleComp.IsCostBounded.pure s0 0).bind fun s0' =>
            (Machine.isQueryBounded_sample (hIn0 s0')).bind fun ⟨_, s0''⟩ =>
              (OracleComp.IsCostBounded.pure s0'' 0).bind fun _ =>
                hq1.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Empty-schedule total call budget for `predictROEnv`, avoiding network-handler bounds. -/
public theorem isQueryBounded_predictROEnv_nil {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg) (q : ℕ → Query) (κ : ℕ) (z : List Bool)
    {t0 t1 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ s, (P.onInput0 κ (q κ) s).IsQueryBounded tStep)
    (hIn1 : ∀ s, (P.onInput1 κ (q κ) s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (predictROEnv P (fun _ => []) (fun _ => []) q κ z)
      (t0 + 2 * t1 + 2 * tStep + 1) := by
  dsimp only [predictROEnv, PlainROProtocol.party1Out, runDirectSched, runVirtual1Sched]
  have hp1 : (do
      let s0 ← P.init0 κ
      let s1 ← P.init1 κ
      let (s0, s1) ← pure (s0, s1)
      let (_, s0) ← P.onInput0 κ (q κ) s0
      let (_, s1) ← pure (s0, s1)
      let (v1?, _) ← P.onInput1 κ (q κ) s1
      pure v1?).IsQueryBounded (t0 + t1 + 2 * tStep) := by
    refine (h0.bind fun s0 => h1.bind fun s1 =>
      (OracleComp.IsCostBounded.pure (s0, s1) 0).bind fun ⟨s0', s1'⟩ =>
        (hIn0 s0').bind fun ⟨_, s0''⟩ =>
          (OracleComp.IsCostBounded.pure (s0'', s1') 0).bind fun ⟨_, s1''⟩ =>
            (hIn1 s1'').bind fun ⟨v1?, _⟩ => OracleComp.IsCostBounded.pure v1? 0).mono (by omega)
  have hq0 : OracleComp.IsQueryBounded (queryParty (n := 2) (In := Query) (Out := Value)
      (AdvQ := RoutedNetQ 2 Query (PlainRONetQ Msg)) (AdvR := RoutedNetR Value (Option Msg))
      0 (q κ)) 1 := OracleComp.IsCostBounded.query (cost := fun _ => 1) _
  refine ((Machine.isQueryBounded_sample hp1).bind fun _ =>
    (Machine.isQueryBounded_sample h1).bind fun s1 =>
      (OracleComp.IsCostBounded.pure s1 0).bind fun _ =>
        hq0.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

end Cslib.Crypto.Protocols.UC.RO
