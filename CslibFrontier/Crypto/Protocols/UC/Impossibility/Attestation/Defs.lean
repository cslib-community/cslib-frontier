/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Attestation
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Definitions for Plain-Model Unauthenticated-Network Attestation Impossibility

This module defines the plain-model two-party unauthenticated-network platform attestation protocol
interface `PlainAttestProtocol`, its UC wrapper `PlainAttestProtocol.toProtocol` (independent
per-party initialization without trusted hardware, PKI, or CRS setup, `O(1)` pair state with empty
initial network state, honest party outputs never overwritten), trace-recording schedule runners
(`runDirectSchedTrace`, `runHonestSchedTrace`, `runForgeSched`), honest completeness and forgery
games (`acceptGame`, `acceptProb`, `forgeGame`, `forgeProb`), distinguishing environments
(`honestAttestEnv`, `forgeAttestEnv`), and protocol/environment call budgets supporting
`CslibFrontier.Crypto.Protocols.UC.Impossibility.Attestation`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Attestation.PlainAttestProtocol`, `PlainAttestNetQ`,
  `AttestRelayDir`: plain-model unauthenticated-network two-party attestation protocol interface,
  network queries, and message-relay directions.
* `Cslib.Crypto.Protocols.UC.Attestation.PlainAttestProtocol.toProtocol`: UC protocol wrapper with
  independent per-party initialization and empty initial network state.
* `Cslib.Crypto.Protocols.UC.Attestation.runDirectSchedTrace`, `keyGenPrefixComp`,
  `attestTailComp`, `runHonestSchedTrace`, `runForgeSched`: direct, passive-relay, and
  host-impersonating schedule runners and phased protocol decompositions.
* `Cslib.Crypto.Protocols.UC.Attestation.PlainAttestProtocol.acceptGame`,
  `PlainAttestProtocol.acceptProb`, `PlainAttestProtocol.forgeGame`,
  `PlainAttestProtocol.forgeProb`: honest attestation completeness and post-keyGen forgery games.
* `Cslib.Crypto.Protocols.UC.Attestation.honestAttestEnv`, `forgeAttestEnv`: passive honest
  environment and active unauthenticated-network forgery/MITM environment at `C = empty`.

## Main results

* `Cslib.Crypto.Protocols.UC.Attestation.PlainAttestProtocol.toProtocol_isBounded`,
  `PlainAttestProtocol.toProtocol_polyBounded`: per-activation and polynomial protocol call
  budgets.
* `Cslib.Crypto.Protocols.UC.Attestation.isExtQueryBounded_honestAttestEnv`,
  `isExtQueryBounded_forgeAttestEnv`: external query budgets
  `2 * |keyGen| + 2 * |attest| + 2 * |verify| + 7` and `2 * |keyGen| + |attest| + |verify| + 4`.
* `Cslib.Crypto.Protocols.UC.Attestation.isQueryBounded_forgeAttestEnv`: total call budget
  (private samples plus external queries) for `forgeAttestEnv`, requiring `send0`/`recv0` budgets
  only when the corresponding relay direction appears in `attestSched ++ verifySched`.
-/

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

/-! ### Plain-model two-party unauthenticated-network attestation protocol -/

/-- Plain-model two-party attestation protocol over an unauthenticated point-to-point network,
with independent per-party initializers `init0` (platform `0`) and `init1` (verifier `1`) and no
trusted hardware, PKI, or CRS setup. -/
public structure PlainAttestProtocol (S0 S1 Msg : Type) : Type where
  /-- Independent initialization sampler for platform `0`. -/
  init0 : ℕ → ProbComp S0
  /-- Independent initialization sampler for verifier `1`. -/
  init1 : ℕ → ProbComp S1
  /-- Party-port transition of platform `0`. -/
  onInput0 : ℕ → AttestInput → S0 → ProbComp (Option AttestOutput × S0)
  /-- Party-port transition of verifier `1`. -/
  onInput1 : ℕ → AttestInput → S1 → ProbComp (Option AttestOutput × S1)
  /-- Outgoing network-message step of platform `0`. -/
  send0 : ℕ → S0 → ProbComp (Option Msg × S0)
  /-- Incoming network-message step of platform `0`. -/
  recv0 : ℕ → Msg → S0 → ProbComp S0
  /-- Outgoing network-message step of verifier `1`. -/
  send1 : ℕ → S1 → ProbComp (Option Msg × S1)
  /-- Incoming network-message step of verifier `1`. -/
  recv1 : ℕ → Msg → S1 → ProbComp S1

/-- Unauthenticated point-to-point network queries for `PlainAttestProtocol`: the adversary may
pull outgoing messages from either party and deliver arbitrary messages to either party. -/
public inductive PlainAttestNetQ (Msg : Type) : Type
  | step0To1
  | deliverTo1 (msg : Msg)
  | step1To0
  | deliverTo0 (msg : Msg)
  deriving DecidableEq, Repr

/-- A single message-relay direction between platform `0` and verifier `1`. -/
public inductive AttestRelayDir : Type
  | toVerifier
  | toHost
  deriving DecidableEq, Repr

/-- UC protocol wrapper for `P : PlainAttestProtocol S0 S1 Msg` over an unauthenticated network
with independent per-party initialization, `O(1)` pair state `S0 x S1`, and empty initial network
state. Party inputs delegate directly to `P.onInput0` / `P.onInput1` without overwriting honest
outputs. -/
@[expose] public def PlainAttestProtocol.toProtocol {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg) :
    Protocol 2 AttestInput AttestOutput (PlainAttestNetQ Msg) (Option Msg) :=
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

/-- Per-activation call budget for `PlainAttestProtocol.toProtocol` from pointwise `ProbComp` call
budgets on the initializer and transition samplers. -/
public theorem PlainAttestProtocol.toProtocol_isBounded {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ) (C : Finset (Fin 2)) {t0 t1 tStep : ℕ}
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
      · simp only [PlainAttestProtocol.toProtocol, hi, ↓reduceIte]
        exact (Machine.isQueryBounded_sample (hIn0 x st.1).bind_pure).mono (le_max_right _ _)
      · simp only [PlainAttestProtocol.toProtocol, hi, ↓reduceIte]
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

/-- Polynomial call budget for `PlainAttestProtocol.toProtocol` from polynomial `ProbComp` call
budgets on the initializer and transition samplers. -/
public theorem PlainAttestProtocol.toProtocol_polyBounded {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg) (p0 p1 pStep : Polynomial ℕ)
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

/-! ### Schedule runners, phased games, and distinguishing environments -/

/-- Execute `sched` directly on local platform and verifier states `(s0, s1)`, recording the
ordered list of optional network messages observed along the schedule. -/
@[expose] public def runDirectSchedTrace {S0 S1 Msg : Type} (P : PlainAttestProtocol S0 S1 Msg)
    (κ : ℕ) : List AttestRelayDir → S0 → S1 → ProbComp (List (Option Msg) × S0 × S1)
  | [], s0, s1 => pure ([], s0, s1)
  | .toVerifier :: rest, s0, s1 => do
    let (m?, s0') ← P.send0 κ s0
    match m? with
    | some m =>
      let s1' ← P.recv1 κ m s1
      let (τ, a, b) ← runDirectSchedTrace P κ rest s0' s1'
      pure (some m :: τ, a, b)
    | none =>
      let (τ, a, b) ← runDirectSchedTrace P κ rest s0' s1
      pure (none :: τ, a, b)
  | .toHost :: rest, s0, s1 => do
    let (m?, s1') ← P.send1 κ s1
    match m? with
    | some m =>
      let s0' ← P.recv0 κ m s0
      let (τ, a, b) ← runDirectSchedTrace P κ rest s0' s1'
      pure (some m :: τ, a, b)
    | none =>
      let (τ, a, b) ← runDirectSchedTrace P κ rest s0 s1'
      pure (none :: τ, a, b)

/-- Direct key-provisioning prefix: initialize `(s0, s1)` independently, trigger `keyGen` on
platform `0`, run `keyGenSched` recording its public transcript `tau`, and poll `pollParams`. -/
@[expose] public def keyGenPrefixComp {S0 S1 Msg : Type} (P : PlainAttestProtocol S0 S1 Msg)
    (κ : ℕ) (keyGenSched : List AttestRelayDir) :
    ProbComp (List (Option Msg) × Option AttestOutput × S0 × S1) := do
  let s0 ← P.init0 κ
  let s1 ← P.init1 κ
  let (_, s0) ← P.onInput0 κ .keyGen s0
  let (τ, s0, s1) ← runDirectSchedTrace P κ keyGenSched s0 s1
  let (rParams, s0) ← P.onInput0 κ .pollParams s0
  pure (τ, rParams, s0, s1)

/-- Post-`pollParams` attestation and verification tail executed on local states `(s0, s1)` under
registered public parameters `(pk, hk)`. -/
@[expose] public def attestTailComp {S0 S1 Msg : Type} (P : PlainAttestProtocol S0 S1 Msg)
    (κ : ℕ) (attestSched verifySched : List AttestRelayDir)
    (eid prog inp out pk hk : List Bool) (s0 : S0) (s1 : S1) : ProbComp Bool := do
  let (_, s0) ← P.onInput0 κ (.install eid prog) s0
  let (_, s0) ← P.onInput0 κ (.attest eid inp out) s0
  let (_, s0, s1) ← runDirectSchedTrace P κ attestSched s0 s1
  let (rQuote, s0) ← P.onInput0 κ .pollQuote s0
  match rQuote with
  | some (.quote sig) =>
    let stmt : QuoteClaim := { eid := eid, prog := prog, inp := inp, out := out }
    let (_, s1) ← P.onInput1 κ (.verify pk hk stmt sig) s1
    let (_, _, s1) ← runDirectSchedTrace P κ verifySched s0 s1
    let (rVer, _) ← P.onInput1 κ .pollVerify s1
    pure (decide (rVer = some (.verified true)))
  | _ => pure false

/-- Honest attestation completeness game: run `keyGenPrefixComp`, require `some (.params pk hk)`,
and run `attestTailComp` on the resulting real `(s0, s1)`. -/
@[expose] public noncomputable def PlainAttestProtocol.acceptGame {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool) : Game :=
  ProbComp.eval do
    let (_, rParams, s0, s1) ← keyGenPrefixComp P κ keyGenSched
    match rParams with
    | some (.params pk hk) =>
      attestTailComp P κ attestSched verifySched eid prog inp out pk hk s0 s1
    | _ => pure false

/-- Honest attestation acceptance probability along `(keyGenSched, attestSched, verifySched)`. -/
@[expose] public noncomputable def PlainAttestProtocol.acceptProb {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool) : ℝ≥0 :=
  Game.succProbability
    (P.acceptGame κ keyGenSched attestSched verifySched eid prog inp out)

/-- Post-`keyGen` forgery/MITM game parameterized by a deterministic host-state reconstruction
`chooseHost tau pk hk`: runs `keyGenPrefixComp`, discards the real platform state `s0`, and runs
`attestTailComp` from `(chooseHost tau pk hk, s1)`. -/
@[expose] public noncomputable def PlainAttestProtocol.forgeGame {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool)
    (chooseHost : List (Option Msg) → List Bool → List Bool → S0) : Game :=
  ProbComp.eval do
    let (τ, rParams, _, s1) ← keyGenPrefixComp P κ keyGenSched
    match rParams with
    | some (.params pk hk) =>
      attestTailComp P κ attestSched verifySched eid prog inp out pk hk
        (chooseHost τ pk hk) s1
    | _ => pure false

/-- Forgery/MITM acceptance probability for a deterministic host-state chooser `chooseHost`. -/
@[expose] public noncomputable def PlainAttestProtocol.forgeProb {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool)
    (chooseHost : List (Option Msg) → List Bool → List Bool → S0) : ℝ≥0 :=
  Game.succProbability
    (P.forgeGame κ keyGenSched attestSched verifySched eid prog inp out chooseHost)

/-- Passively relay `sched` between honest platform `0` and verifier `1` through the dummy
adversary, returning the observed transcript `List (Option Msg)`. -/
@[expose] public def runHonestSchedTrace (Msg : Type) :
    List AttestRelayDir →
      ProbOracleComp (execSpec 2 AttestInput AttestOutput
        (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
        (RoutedNetR AttestOutput (Option Msg))) (List (Option Msg))
  | [] => pure []
  | .toVerifier :: rest => do
    let r ← queryAdv (.inr .step0To1)
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliverTo1 m))
      let τ ← runHonestSchedTrace Msg rest
      pure (some m :: τ)
    | _ =>
      let τ ← runHonestSchedTrace Msg rest
      pure (none :: τ)
  | .toHost :: rest => do
    let r ← queryAdv (.inr .step1To0)
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliverTo0 m))
      let τ ← runHonestSchedTrace Msg rest
      pure (some m :: τ)
    | _ =>
      let τ ← runHonestSchedTrace Msg rest
      pure (none :: τ)

/-- Execute `sched` from a locally simulated platform state `s0` against real verifier `1` via the
unauthenticated network queries `deliverTo1` and `step1To0` (never contacting party `0`). -/
@[expose] public def runForgeSched {S0 S1 Msg : Type} (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ) :
    List AttestRelayDir → S0 →
      ProbOracleComp (execSpec 2 AttestInput AttestOutput
        (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
        (RoutedNetR AttestOutput (Option Msg))) S0
  | [], s0 => pure s0
  | .toVerifier :: rest, s0 => do
    let (m?, s0') ← ProbOracleComp.sample (P.send0 κ s0)
    match m? with
    | some m =>
      let _ ← queryAdv (.inr (.deliverTo1 m))
      runForgeSched P κ rest s0'
    | none => runForgeSched P κ rest s0'
  | .toHost :: rest, s0 => do
    let r ← queryAdv (.inr .step1To0)
    match r with
    | .inr (some m) =>
      let s0' ← ProbOracleComp.sample (P.recv0 κ m s0)
      runForgeSched P κ rest s0'
    | _ => runForgeSched P κ rest s0

/-- Honest passive-relay attestation environment at `C = empty`: provisions `(pk, hk)` on party
`0`, installs `(eid kappa, prog kappa)`, requests and polls a quote on `(inp kappa, out kappa)`,
asks party `1` to verify `(pk, hk, stmt, sig)`, and checks for `some (.verified true)`. -/
@[expose] public def honestAttestEnv (Msg : Type)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool) :
    Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)) :=
  fun κ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← runHonestSchedTrace Msg (keyGenSched κ)
    let rParams ← queryParty 0 .pollParams
    match rParams with
    | some (.params pk hk) =>
      let _ ← queryParty 0 (.install (eid κ) (prog κ))
      let _ ← queryParty 0 (.attest (eid κ) (inp κ) (out κ))
      let _ ← runHonestSchedTrace Msg (attestSched κ)
      let rQuote ← queryParty 0 .pollQuote
      match rQuote with
      | some (.quote sig) =>
        let stmt : QuoteClaim := { eid := eid κ, prog := prog κ, inp := inp κ, out := out κ }
        let _ ← queryParty 1 (.verify pk hk stmt sig)
        let _ ← runHonestSchedTrace Msg (verifySched κ)
        let rVer ← queryParty 1 .pollVerify
        pure (decide (rVer = some (.verified true)))
      | _ => pure false
    | _ => pure false

/-- Active unauthenticated-network forgery/MITM environment at `C = empty`: provisions `(pk, hk)`
on honest party `0` while passively recording `keyGenSched`'s transcript `tau`, never invokes
`install` or `attest` on real party `0`, reconstructs a local host state `chooseHost kappa tau pk
hk`, simulates platform `0` locally against real verifier `1` along `attestSched` and
`verifySched`, and checks whether verifier `1` polls `some (.verified true)`. -/
@[expose] public def forgeAttestEnv {S0 S1 Msg : Type} (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (chooseHost : ℕ → List (Option Msg) → List Bool → List Bool → S0) :
    Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)) :=
  fun κ _ => do
    let _ ← queryParty 0 .keyGen
    let τ ← runHonestSchedTrace Msg (keyGenSched κ)
    let rParams ← queryParty 0 .pollParams
    match rParams with
    | some (.params pk hk) =>
      let s0 := chooseHost κ τ pk hk
      let (_, s0) ← ProbOracleComp.sample (P.onInput0 κ (.install (eid κ) (prog κ)) s0)
      let (_, s0) ← ProbOracleComp.sample (P.onInput0 κ (.attest (eid κ) (inp κ) (out κ)) s0)
      let s0 ← runForgeSched P κ (attestSched κ) s0
      let (rQuote, s0) ← ProbOracleComp.sample (P.onInput0 κ .pollQuote s0)
      match rQuote with
      | some (.quote sig) =>
        let stmt : QuoteClaim := { eid := eid κ, prog := prog κ, inp := inp κ, out := out κ }
        let _ ← queryParty 1 (.verify pk hk stmt sig)
        let _ ← runForgeSched P κ (verifySched κ) s0
        let rVer ← queryParty 1 .pollVerify
        pure (decide (rVer = some (.verified true)))
      | _ => pure false
    | _ => pure false

/-! ### External and total query budgets -/

private theorem qb_runHonestSchedTrace (Msg : Type) (cost : ℕ) (sched : List AttestRelayDir) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => cost) (fun _ => 1))
      (runHonestSchedTrace Msg sched) (2 * sched.length) := by
  induction sched with
  | nil => exact OracleComp.IsCostBounded.pure [] 0
  | cons dir rest ih =>
    cases dir <;> dsimp only [runHonestSchedTrace, List.length_cons]
    all_goals
      refine ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => cost) (fun _ => 1))
        (Sum.inr _)).bind (m := 2 * rest.length + 1) fun r => ?_).mono ?_
      · rcases r with _ | (_ | m)
        · exact ih.bind_pure.mono (by omega)
        · exact ih.bind_pure.mono (by omega)
        · refine ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => cost) (fun _ => 1))
            (Sum.inr _)).bind (m := 2 * rest.length) fun _ => ih.bind_pure).mono ?_
          simp only [Sum.elim_inr]
          omega
      · simp only [Sum.elim_inr]
        omega

private theorem extQB_runForgeSched {S0 S1 Msg : Type} (P : PlainAttestProtocol S0 S1 Msg)
    (κ : ℕ) (sched : List AttestRelayDir) (s0 : S0) :
    ProbOracleComp.IsQueryBounded (runForgeSched P κ sched s0) sched.length := by
  induction sched generalizing s0 with
  | nil => exact OracleComp.IsCostBounded.pure s0 0
  | cons dir rest ih =>
    cases dir with
    | toVerifier =>
      dsimp only [runForgeSched, List.length_cons]
      refine ProbOracleComp.isCostBounded_sample_bind fun ⟨m?, s0'⟩ => ?_
      cases m? with
      | none => exact (ih s0').mono (by omega)
      | some _ =>
        exact ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun _ => ih s0'
    | toHost =>
      dsimp only [runForgeSched, List.length_cons]
      refine ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih s0
      · exact ih s0
      · exact ProbOracleComp.isCostBounded_sample_bind fun s0' => ih s0'

private theorem totalQB_runForgeSched {S0 S1 Msg : Type} (P : PlainAttestProtocol S0 S1 Msg)
    (κ : ℕ) {tStep : ℕ} (sched : List AttestRelayDir)
    (hS0 : .toVerifier ∈ sched → ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : .toHost ∈ sched → ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (s0 : S0) :
    OracleComp.IsQueryBounded (runForgeSched P κ sched s0) (sched.length * (tStep + 1)) := by
  induction sched generalizing s0 with
  | nil =>
    exact (OracleComp.IsCostBounded.pure s0 0).mono (by simp)
  | cons dir rest ih =>
    have ih' := ih (fun h => hS0 (List.mem_cons_of_mem _ h))
      (fun h => hR0 (List.mem_cons_of_mem _ h))
    cases dir with
    | toVerifier =>
      dsimp only [runForgeSched, List.length_cons]
      have hs := Machine.isQueryBounded_sample
        (I := execSpec 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
          (RoutedNetR AttestOutput (Option Msg)))
        (hS0 (List.mem_cons_self ..) s0)
      have hstep : (rest.length + 1) * (tStep + 1) =
          tStep + (1 + rest.length * (tStep + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      refine (hs.bind (m := 1 + rest.length * (tStep + 1)) fun ⟨m?, s0'⟩ => ?_).mono (by omega)
      cases m? with
      | none => exact (ih' s0').mono (by omega)
      | some m =>
        exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
          (Sum.inr (Sum.inr (Sum.inr (PlainAttestNetQ.deliverTo1 m))))).bind
            (m := rest.length * (tStep + 1)) fun _ => ih' s0').mono (by omega)
    | toHost =>
      dsimp only [runForgeSched, List.length_cons]
      have hstep : (rest.length + 1) * (tStep + 1) =
          1 + (tStep + rest.length * (tStep + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (Sum.inr (Sum.inr (Sum.inr PlainAttestNetQ.step1To0)))).bind
          (m := tStep + rest.length * (tStep + 1)) fun r => ?_).mono (by omega)
      rcases r with _ | (_ | m)
      · exact (ih' s0).mono (by omega)
      · exact (ih' s0).mono (by omega)
      · exact ((Machine.isQueryBounded_sample (hR0 (List.mem_cons_self ..) m s0)).bind
          (m := rest.length * (tStep + 1)) fun s0' => ih' s0').mono (by omega)

/-- External query budget `2 * |keyGen| + 2 * |attest| + 2 * |verify| + 7` for
`honestAttestEnv`. -/
public theorem isExtQueryBounded_honestAttestEnv (Msg : Type)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (honestAttestEnv Msg keyGenSched attestSched verifySched eid prog inp out κ z)
      (2 * (keyGenSched κ).length + 2 * (attestSched κ).length +
        2 * (verifySched κ).length + 7) := by
  dsimp only [honestAttestEnv]
  refine (ProbOracleComp.isCostBounded_query_bind
    (n := 2 * (keyGenSched κ).length + (2 * (attestSched κ).length +
      2 * (verifySched κ).length + 6)) fun _ =>
    (qb_runHonestSchedTrace Msg 0 (keyGenSched κ)).bind
      (m := 2 * (attestSched κ).length + 2 * (verifySched κ).length + 6) fun _ =>
      ProbOracleComp.isCostBounded_query_bind
        (n := 2 * (attestSched κ).length + 2 * (verifySched κ).length + 5) fun rParams => ?_).mono
    (by omega)
  cases rParams with
  | none => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  | some o =>
    cases o with
    | params pk hk =>
      refine (ProbOracleComp.isCostBounded_query_bind
        (n := 2 * (attestSched κ).length + 2 * (verifySched κ).length + 4) fun _ =>
        ProbOracleComp.isCostBounded_query_bind
          (n := 2 * (attestSched κ).length + 2 * (verifySched κ).length + 3) fun _ =>
          (qb_runHonestSchedTrace Msg 0 (attestSched κ)).bind
            (m := 2 * (verifySched κ).length + 3) fun _ =>
            ProbOracleComp.isCostBounded_query_bind
              (n := 2 * (verifySched κ).length + 2) fun rQuote => ?_).mono (by omega)
      cases rQuote with
      | none => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
      | some o' =>
        cases o' with
        | quote sig =>
          exact (ProbOracleComp.isCostBounded_query_bind
            (n := 2 * (verifySched κ).length + 1) fun _ =>
            (qb_runHonestSchedTrace Msg 0 (verifySched κ)).bind (m := 1) fun _ =>
              ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
    | _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

/-- External query budget `2 * |keyGen| + |attest| + |verify| + 4` for `forgeAttestEnv`
(independent of `P`'s internal coin counts and of `chooseHost`). -/
public theorem isExtQueryBounded_forgeAttestEnv {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (chooseHost : ℕ → List (Option Msg) → List Bool → List Bool → S0)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out chooseHost κ z)
      (2 * (keyGenSched κ).length + (attestSched κ).length + (verifySched κ).length + 4) := by
  dsimp only [forgeAttestEnv]
  refine (ProbOracleComp.isCostBounded_query_bind
    (n := 2 * (keyGenSched κ).length + ((attestSched κ).length + (verifySched κ).length + 3))
      fun _ =>
    (qb_runHonestSchedTrace Msg 0 (keyGenSched κ)).bind
      (m := (attestSched κ).length + (verifySched κ).length + 3) fun _ =>
      ProbOracleComp.isCostBounded_query_bind
        (n := (attestSched κ).length + (verifySched κ).length + 2) fun rParams => ?_).mono
    (by omega)
  cases rParams with
  | none => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  | some o =>
    cases o with
    | params pk hk =>
      refine ProbOracleComp.isCostBounded_sample_bind fun ⟨_, s0⟩ =>
        ProbOracleComp.isCostBounded_sample_bind fun ⟨_, s0⟩ =>
          ((extQB_runForgeSched P κ (attestSched κ) s0).bind
            (m := (verifySched κ).length + 2) fun s0 =>
            ProbOracleComp.isCostBounded_sample_bind fun ⟨rQuote, s0⟩ => ?_).mono (by omega)
      cases rQuote with
      | none => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
      | some o' =>
        cases o' with
        | quote sig =>
          exact (ProbOracleComp.isCostBounded_query_bind
            (n := (verifySched κ).length + 1) fun _ =>
            (extQB_runForgeSched P κ (verifySched κ) s0).bind (m := 1) fun _ =>
              ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
    | _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

/-- Total call budget (private samples plus external queries) for `forgeAttestEnv`, charging
`P.onInput0` for `install`/`attest`/`pollQuote` and requiring `send0`/`recv0` budgets only when
the corresponding direction appears in `attestSched kappa ++ verifySched kappa`. -/
public theorem isQueryBounded_forgeAttestEnv {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (chooseHost : ℕ → List (Option Msg) → List Bool → List Bool → S0)
    (κ : ℕ) (z : List Bool) {tStep : ℕ}
    (hInst : ∀ s, (P.onInput0 κ (.install (eid κ) (prog κ)) s).IsQueryBounded tStep)
    (hAtt : ∀ s, (P.onInput0 κ (.attest (eid κ) (inp κ) (out κ)) s).IsQueryBounded tStep)
    (hPollQ : ∀ s, (P.onInput0 κ .pollQuote s).IsQueryBounded tStep)
    (hS0 : .toVerifier ∈ attestSched κ ++ verifySched κ →
      ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : .toHost ∈ attestSched κ ++ verifySched κ →
      ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded
      (forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out chooseHost κ z)
      (2 * (keyGenSched κ).length + 4 + 3 * tStep +
        ((attestSched κ).length + (verifySched κ).length) * (tStep + 1)) := by
  have hqKG : OracleComp.IsQueryBounded (runHonestSchedTrace Msg (keyGenSched κ))
      (2 * (keyGenSched κ).length) :=
    (qb_runHonestSchedTrace Msg 1 (keyGenSched κ)).of_le fun q => by cases q <;> rfl
  let aN := (attestSched κ).length * (tStep + 1)
  let vN := (verifySched κ).length * (tStep + 1)
  let tailN := tStep + (tStep + (aN + (tStep + (vN + 2))))
  have htot : 1 + (2 * (keyGenSched κ).length + (1 + tailN)) ≤
      2 * (keyGenSched κ).length + 4 + 3 * tStep +
        ((attestSched κ).length + (verifySched κ).length) * (tStep + 1) := by
    dsimp only [tailN, aN, vN]
    rw [Nat.add_mul]
    omega
  dsimp only [forgeAttestEnv]
  refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
    (Sum.inr (Sum.inl ((0 : Fin 2), AttestInput.keyGen)))).bind
      (m := 2 * (keyGenSched κ).length + (1 + tailN)) fun _ =>
    hqKG.bind (m := 1 + tailN) fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (Sum.inr (Sum.inl ((0 : Fin 2), AttestInput.pollParams)))).bind
          (m := tailN) fun rParams => ?_).mono htot
  rcases rParams with _ | o
  · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  · cases o with
    | params pk hk =>
      refine (Machine.isQueryBounded_sample (hInst _)).bind
        (m := tStep + (aN + (tStep + (vN + 2)))) fun ⟨_, s0⟩ =>
        (Machine.isQueryBounded_sample (hAtt s0)).bind (m := aN + (tStep + (vN + 2)))
          fun ⟨_, s0⟩ =>
          (totalQB_runForgeSched P κ (attestSched κ) (fun h => hS0 (List.mem_append_left _ h))
            (fun h => hR0 (List.mem_append_left _ h)) s0).bind (m := tStep + (vN + 2)) fun s0 =>
            (Machine.isQueryBounded_sample (hPollQ s0)).bind (m := vN + 2) fun ⟨rQuote, s0⟩ => ?_
      rcases rQuote with _ | o'
      · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
      · cases o' with
        | quote sig =>
          exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
            (Sum.inr (Sum.inl ((1 : Fin 2), AttestInput.verify pk hk
              { eid := eid κ, prog := prog κ, inp := inp κ, out := out κ } sig)))).bind
              (m := vN + 1) fun _ =>
            (totalQB_runForgeSched P κ (verifySched κ) (fun h => hS0 (List.mem_append_right _ h))
              (fun h => hR0 (List.mem_append_right _ h)) s0).bind (m := 1) fun _ =>
              (OracleComp.IsCostBounded.query (cost := fun _ => 1)
                (Sum.inr (Sum.inl ((1 : Fin 2), AttestInput.pollVerify)))).bind (m := 0) fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
    | _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

end Cslib.Crypto.Protocols.UC.Attestation
