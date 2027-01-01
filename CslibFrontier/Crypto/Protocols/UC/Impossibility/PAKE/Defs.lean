/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.IdealStep
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Plain-Model UC PAKE Protocol Interface, Environments, and Call Budgets

This module defines the two-party, finite-round, plain-model `PlainPAKEProtocol` interface, its
`UC.Protocol` embedding `PlainPAKEProtocol.toProtocol`, the honest-agreement game
`PlainPAKEProtocol.acceptGame`, the distinguishing environments (`honestPAKEEnv`, `pakeMatchEnv`,
`pakeExtractEnv`), and their total-call, polynomial, and external-query budgets.

All definitions and theorems are original library infrastructure (`sources := []`) in the
statistical, unbounded-local-computation, static-corruption, call-bounded, pull-based UC port model.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKENetQ`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKENetR`,
  `Cslib.Crypto.Protocols.UC.PAKE.PAKEP0State`,
  `Cslib.Crypto.Protocols.UC.PAKE.PAKEP1State`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKESim`.
* `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.startRound0`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.handleInput`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.handleNet`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.toProtocol`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.LocalBounded`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.Party1Bounded`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.honestLoop`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.acceptGame`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.acceptProb`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.PerfectlyComplete`.
* `Cslib.Crypto.Protocols.UC.PAKE.pakeMatchLoop`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeMatchEnv`,
  `Cslib.Crypto.Protocols.UC.PAKE.honestPAKEEnvLoop`,
  `Cslib.Crypto.Protocols.UC.PAKE.honestPAKEEnv`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeExtractLoop`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeExtractEnv`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.toProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.toProtocol_polyBounded`.
* `Cslib.Crypto.Protocols.UC.PAKE.isQueryBounded_pakeMatchEnv`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeMatchEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKE.isExtQueryBounded_pakeMatchEnv`.
* `Cslib.Crypto.Protocols.UC.PAKE.isQueryBounded_pakeExtractEnv`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeExtractEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKE.isExtQueryBounded_pakeExtractEnv`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
-/

namespace Cslib.Crypto.Protocols.UC.PAKE

open Polynomial Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### 1. Plain-model finite-round PAKE protocol interface -/

/-- Network queries for a plain-model two-party alternating-message PAKE protocol. -/
public inductive PlainPAKENetQ (Msg : Type) : Type
  | readMsg0
  | deliverTo1 (m : Msg)
  | readMsg1
  | deliverTo0 (m : Msg)
  deriving DecidableEq, Repr

/-- Network replies for a plain-model two-party alternating-message PAKE protocol. -/
public inductive PlainPAKENetR (Msg : Type) : Type
  | msg0 (m : Option Msg)
  | msg1 (m : Option Msg)
  | ack
  deriving DecidableEq, Repr

/-- Local state of party `0` in a `PlainPAKEProtocol`. -/
public inductive PAKEP0State (State0 Msg Key : Type) : Type
  | idle
  | sending (sid : PAKESessionId) (t : ℕ) (m : Msg) (st : State0)
  | done (sid : PAKESessionId) (k : Option Key)
  deriving DecidableEq, Repr

/-- Local state of party `1` in a `PlainPAKEProtocol`. -/
public inductive PAKEP1State (State1 Msg Key : Type) : Type
  | idle
  | waiting (sid : PAKESessionId) (t : ℕ) (out : Option Msg) (st : State1)
  | done (sid : PAKESessionId) (out : Option Msg) (k : Option Key)
  deriving DecidableEq, Repr

/-- Plain-model two-party finite-round symmetric PAKE protocol without trusted setup. -/
public structure PlainPAKEProtocol (State0 State1 Msg Key : Type) : Type where
  /-- Fixed number of alternating message rounds at security parameter `k`. -/
  rounds : ℕ → ℕ
  /-- Party `0` initialization algorithm on `(k, sid, pw)`. -/
  init0 : ℕ → PAKESessionId → List Bool → ProbComp State0
  /-- Party `1` initialization algorithm on `(k, sid, pw)`. -/
  init1 : ℕ → PAKESessionId → List Bool → ProbComp State1
  /-- Party `0` round-`t` message-sending algorithm. -/
  send0 : ℕ → ℕ → State0 → ProbComp (Msg × State0)
  /-- Party `1` round-`t` receive-and-reply algorithm. -/
  step1 : ℕ → ℕ → State1 → Msg → ProbComp (Msg × State1)
  /-- Party `0` round-`t` message-receiving algorithm. -/
  recv0 : ℕ → ℕ → State0 → Msg → ProbComp State0
  /-- Party `0` final key-derivation algorithm. -/
  finish0 : ℕ → State0 → ProbComp (Option Key)
  /-- Party `1` final key-derivation algorithm. -/
  finish1 : ℕ → State1 → ProbComp (Option Key)

/-- Dummy-adversary simulator interface for `PlainPAKEProtocol` against `fpake`. -/
public abbrev PlainPAKESim (Msg Key : Type) : Type 1 :=
  Adversary 2 (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
    (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))
    (RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (RoutedNetR (PAKEOutput Key) PAKEBackR)

section ProtocolDef
variable {State0 State1 Msg Key : Type}

/-- Advance party `0` at round `t` (send next message or finish). -/
@[expose] public def PlainPAKEProtocol.startRound0
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (sid : PAKESessionId) (t : ℕ) (st : State0) : ProbComp (PAKEP0State State0 Msg Key) :=
  if t < prot.rounds κ then do
    let (m, st') ← prot.send0 κ t st
    return .sending sid t m st'
  else do
    let k ← prot.finish0 κ st
    return .done sid k

/-- Party-port transition of `prot.toProtocol`. -/
@[expose] public def PlainPAKEProtocol.handleInput
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (i : Fin 2) (x : PAKEInput)
    (s : PAKEP0State State0 Msg Key × PAKEP1State State1 Msg Key) :
    ProbComp (Option (PAKEOutput Key) ×
      (PAKEP0State State0 Msg Key × PAKEP1State State1 Msg Key)) :=
  match i, x, s with
  | 0, .newSession sid pw, (.idle, s₂) => do
    let st₀ ← prot.init0 κ sid pw
    let p₀ ← prot.startRound0 κ sid 0 st₀
    return (none, (p₀, s₂))
  | 0, .poll sid, (.done sid' k, _) =>
    pure (if sid = sid' then k.map .key else none, s)
  | 1, .newSession sid pw, (s₁, .idle) => do
    let st₁ ← prot.init1 κ sid pw
    if 0 < prot.rounds κ then return (none, (s₁, .waiting sid 0 none st₁))
    else do
      let k ← prot.finish1 κ st₁
      return (none, (s₁, .done sid none k))
  | 1, .poll sid, (_, .done sid' _ k) =>
    pure (if sid = sid' then k.map .key else none, s)
  | _, _, _ => pure (none, s)

/-- Plain-model network transition of `prot.toProtocol`. -/
@[expose] public def PlainPAKEProtocol.handleNet
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (q : PlainPAKENetQ Msg)
    (s : PAKEP0State State0 Msg Key × PAKEP1State State1 Msg Key) :
    ProbComp (PlainPAKENetR Msg × (PAKEP0State State0 Msg Key × PAKEP1State State1 Msg Key)) :=
  match q with
  | .readMsg0 => pure (match s.1 with | .sending _ _ m _ => .msg0 (some m) | _ => .msg0 none, s)
  | .readMsg1 => pure (match s.2 with
      | .waiting _ _ out _ | .done _ out _ => .msg1 out | .idle => .msg1 none, s)
  | .deliverTo1 m₀ =>
    match s.2 with
    | .waiting sid t _ st₁ => do
      let (m₁, st₁') ← prot.step1 κ t st₁ m₀
      if t + 1 < prot.rounds κ then return (.ack, (s.1, .waiting sid (t + 1) (some m₁) st₁'))
      else do
        let k₁ ← prot.finish1 κ st₁'
        return (.ack, (s.1, .done sid (some m₁) k₁))
    | _ => pure (.ack, s)
  | .deliverTo0 m₁ =>
    match s.1 with
    | .sending sid t _ st₀ => do
      let st₀' ← prot.recv0 κ t st₀ m₁
      let p₀ ← prot.startRound0 κ sid (t + 1) st₀'
      return (.ack, (p₀, s.2))
    | _ => pure (.ack, s)

/-- Compile a `PlainPAKEProtocol` into a two-party plain-model UC `Protocol`. -/
@[expose] public def PlainPAKEProtocol.toProtocol
    (prot : PlainPAKEProtocol State0 State1 Msg Key) :
    Protocol 2 PAKEInput (PAKEOutput Key) (PlainPAKENetQ Msg) (PlainPAKENetR Msg) :=
  fun κ _ => {
    State := PAKEP0State State0 Msg Key × PAKEP1State State1 Msg Key
    init := pure (.idle, .idle)
    handle
      | .inl (i, x), s => ProbOracleComp.sample (prot.handleInput κ i x s)
      | .inr q, s => ProbOracleComp.sample (prot.handleNet κ q s) }

/-- Uniform per-algorithm call-budget predicate for `prot` at `k`. -/
@[expose] public def PlainPAKEProtocol.LocalBounded
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (κ B : ℕ) : Prop :=
  (∀ sid pw, (prot.init0 κ sid pw).IsQueryBounded B) ∧
  (∀ sid pw, (prot.init1 κ sid pw).IsQueryBounded B) ∧
  (∀ t st, (prot.send0 κ t st).IsQueryBounded B) ∧
  (∀ t st m, (prot.step1 κ t st m).IsQueryBounded B) ∧
  (∀ t st m, (prot.recv0 κ t st m).IsQueryBounded B) ∧
  (∀ st, (prot.finish0 κ st).IsQueryBounded B) ∧
  (∀ st, (prot.finish1 κ st).IsQueryBounded B)

/-- Uniform party-`1` call-budget predicate for `prot` at `k`. -/
@[expose] public def PlainPAKEProtocol.Party1Bounded
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (κ B : ℕ) : Prop :=
  (∀ sid pw, (prot.init1 κ sid pw).IsQueryBounded B) ∧
  (∀ t st m, (prot.step1 κ t st m).IsQueryBounded B) ∧
  (∀ st, (prot.finish1 κ st).IsQueryBounded B)

/-- `LocalBounded` implies `Party1Bounded`. -/
public theorem PlainPAKEProtocol.LocalBounded.party1Bounded
    {prot : PlainPAKEProtocol State0 State1 Msg Key} {κ B : ℕ}
    (h : prot.LocalBounded κ B) : prot.Party1Bounded κ B :=
  ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩

private theorem startRound0_isQueryBounded (prot : PlainPAKEProtocol State0 State1 Msg Key)
    {κ B : ℕ} (hB : prot.LocalBounded κ B) (sid : PAKESessionId) (t : ℕ) (st : State0) :
    (prot.startRound0 κ sid t st).IsQueryBounded B := by
  dsimp only [PlainPAKEProtocol.startRound0]
  split_ifs
  · exact (hB.2.2.1 t st).bind_pure
  · exact (hB.2.2.2.2.2.1 st).bind_pure

/-- `prot.toProtocol k C` has per-activation call budget `2 * B` when `prot.LocalBounded k B`. -/
public theorem PlainPAKEProtocol.toProtocol_isBounded
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    {κ B : ℕ} (hB : prot.LocalBounded κ B) (C : Finset (Fin 2)) :
    (prot.toProtocol κ C).IsBounded (2 * B) := by
  have h2 : B + B = 2 * B := by omega
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · refine Machine.isQueryBounded_sample ?_
    rcases s with ⟨p₀, p₁⟩
    fin_cases i
    · cases x with
      | newSession sid pw =>
        cases p₀ with
        | idle =>
          simp only [PlainPAKEProtocol.handleInput]
          exact h2 ▸ (hB.1 sid pw).bind fun st =>
            (startRound0_isQueryBounded prot hB sid 0 st).bind_pure
        | sending _ _ _ _ | done _ _ =>
          simp only [PlainPAKEProtocol.handleInput]
          exact .pure _ _
      | poll _ => cases p₀ <;> simp only [PlainPAKEProtocol.handleInput] <;> exact .pure _ _
    · cases x with
      | newSession sid pw =>
        cases p₁ with
        | idle =>
          simp only [PlainPAKEProtocol.handleInput]
          exact h2 ▸ (hB.2.1 sid pw).bind fun st => by
            split_ifs
            · exact (OracleComp.IsCostBounded.pure _ _).mono (Nat.zero_le B)
            · exact (hB.2.2.2.2.2.2 st).bind_pure
        | waiting _ _ _ _ | done _ _ _ =>
          simp only [PlainPAKEProtocol.handleInput]
          exact .pure _ _
      | poll _ => cases p₁ <;> simp only [PlainPAKEProtocol.handleInput] <;> exact .pure _ _
  · refine Machine.isQueryBounded_sample ?_
    dsimp only [PlainPAKEProtocol.handleNet]
    cases q with
    | readMsg0 | readMsg1 => exact .pure _ _
    | deliverTo1 m₀ =>
      cases s.2 with
      | waiting _ t _ st₁ =>
        refine h2 ▸ (hB.2.2.2.1 t st₁ m₀).bind fun y => ?_
        split_ifs
        · exact .pure _ _
        · exact (hB.2.2.2.2.2.2 y.2).bind_pure
      | idle | done _ _ _ => exact .pure _ _
    | deliverTo0 m₁ =>
      cases s.1 with
      | sending sid t _ st₀ =>
        exact h2 ▸ (hB.2.2.2.2.1 t st₀ m₁).bind fun st₀' =>
          (startRound0_isQueryBounded prot hB sid (t + 1) st₀').bind_pure
      | idle | done _ _ => exact .pure _ _

/-- Polynomial per-activation call budget `2 * pB` for `prot.toProtocol`. -/
public theorem PlainPAKEProtocol.toProtocol_polyBounded
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    {pB : Polynomial ℕ} (hB : ∀ κ, prot.LocalBounded κ (pB.eval κ)) :
    prot.toProtocol.PolyBounded (2 * pB) := fun κ C => by
  simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat] using prot.toProtocol_isBounded (hB κ) C

/-- Run `rem` remaining alternating exchanges starting at exchange index `t`. -/
@[expose] public def PlainPAKEProtocol.honestLoop
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) : ℕ → ℕ → State0 → State1 → ProbComp (State0 × State1)
  | 0, _, st₀, st₁ => pure (st₀, st₁)
  | rem + 1, t, st₀, st₁ => do
    let (m₀, st₀') ← prot.send0 κ t st₀
    let (m₁, st₁') ← prot.step1 κ t st₁ m₀
    let st₀'' ← prot.recv0 κ t st₀' m₁
    prot.honestLoop κ rem (t + 1) st₀'' st₁'

/-- Honest key-agreement game for `prot` on `(samplePwd, sid)`. -/
@[expose] public noncomputable def PlainPAKEProtocol.acceptGame [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) (κ : ℕ) : Game :=
  (do
    let pw ← samplePwd κ
    let st₀ ← prot.init0 κ sid pw
    let st₁ ← prot.init1 κ sid pw
    let (st₀', st₁') ← prot.honestLoop κ (prot.rounds κ) 0 st₀ st₁
    let k₀ ← prot.finish0 κ st₀'
    let k₁ ← prot.finish1 κ st₁'
    return match k₀, k₁ with | some a, some b => decide (a = b) | _, _ => false).eval

/-- Probability that an honest execution of `prot` agrees on a non-`none` session key. -/
@[expose] public noncomputable def PlainPAKEProtocol.acceptProb [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) (κ : ℕ) : ℝ≥0 :=
  Game.succProbability (prot.acceptGame samplePwd sid κ)

/-- Perfect key-agreement completeness of `prot` on `(samplePwd, sid)`. -/
@[expose] public def PlainPAKEProtocol.PerfectlyComplete [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) : Prop :=
  ∀ κ, prot.acceptProb samplePwd sid κ = 1

end ProtocolDef

/-! ### 2. Distinguishing environments and call budgets -/

section Environments
variable {State0 State1 Msg Key : Type}

/-- Relay `rem` exchanges of honest party `1` inside `pakeMatchEnv`. -/
@[expose] public def pakeMatchLoop (prot : PlainPAKEProtocol State0 State1 Msg Key) (κ : ℕ) :
    ℕ → ℕ → State1 → ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))) (Option State1)
  | 0, _, st₁ => pure (some st₁)
  | rem + 1, t, st₁ => do
    match ← queryAdv (.inr .readMsg0) with
    | .inr (.msg0 (some m₀)) => do
      let (m₁, st₁') ← ProbOracleComp.sample (prot.step1 κ t st₁ m₀)
      let _ ← queryAdv (.inr (.deliverTo0 m₁))
      pakeMatchLoop prot κ rem (t + 1) st₁'
    | _ => pure none

/-- Corrupted-party-`1` matching environment (`C = {1}`). -/
@[expose] public def pakeMatchEnv [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) :
    Environment 2 PAKEInput (PAKEOutput Key) (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg)) := fun κ _ => do
  let pw ← ProbOracleComp.sample (samplePwd κ)
  let _ ← queryParty 0 (.newSession sid pw)
  let st₁ ← ProbOracleComp.sample (prot.init1 κ sid pw)
  match ← pakeMatchLoop prot κ (prot.rounds κ) 0 st₁ with
  | some st₁' => do
    let out₀ ← queryParty 0 (.poll sid)
    let k₁? ← ProbOracleComp.sample (prot.finish1 κ st₁')
    return match k₁?, out₀ with | some k₁, some (.key k₀) => decide (k₀ = k₁) | _, _ => false
  | none => return false

/-- Relay `rem` exchanges inside `honestPAKEEnv`. -/
@[expose] public def honestPAKEEnvLoop (Msg Key : Type) :
    ℕ → ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))) Bool
  | 0 => pure true
  | rem + 1 => do
    match ← queryAdv (.inr .readMsg0) with
    | .inr (.msg0 (some m₀)) => do
      let _ ← queryAdv (.inr (.deliverTo1 m₀))
      match ← queryAdv (.inr .readMsg1) with
      | .inr (.msg1 (some m₁)) => do
        let _ ← queryAdv (.inr (.deliverTo0 m₁))
        honestPAKEEnvLoop Msg Key rem
      | _ => pure false
    | _ => pure false

/-- Honest-execution environment (`C = empty`) relaying all `rounds k` exchanges. -/
@[expose] public def honestPAKEEnv [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) :
    Environment 2 PAKEInput (PAKEOutput Key) (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg)) := fun κ _ => do
  let pw ← ProbOracleComp.sample (samplePwd κ)
  let _ ← queryParty 0 (.newSession sid pw)
  let _ ← queryParty 1 (.newSession sid pw)
  if ← honestPAKEEnvLoop Msg Key (prot.rounds κ) then do
    let out₀ ← queryParty 0 (.poll sid)
    let out₁ ← queryParty 1 (.poll sid)
    return match out₀, out₁ with | some (.key a), some (.key b) => decide (a = b) | _, _ => false
  else return false

/-- Run `rem` exchanges embedding `S1 k {1}` against honest party `1` via `runUntilTestPwd`. -/
@[expose] public def pakeExtractLoop (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) :
    ℕ → (S₁ κ {1}).State → Bool → ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))) (Option (List Bool))
  | 0, _, _ => pure none
  | rem + 1, stS, comp => do
    match ← ProbOracleComp.sample
        (runUntilTestPwd sid (((S₁ κ {1}).handle (.inr .readMsg0)).run stS) comp) with
    | .inl g => pure (some g)
    | .inr ((.inr (.msg0 (some m₀)), stS'), comp') => do
      let _ ← queryAdv (.inr (.deliverTo1 m₀))
      match ← queryAdv (.inr .readMsg1) with
      | .inr (.msg1 (some m₁)) => do
        match ← ProbOracleComp.sample
            (runUntilTestPwd sid (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') comp') with
        | .inl g => pure (some g)
        | .inr ((_, stS''), comp'') => pakeExtractLoop sid S₁ κ rem stS'' comp''
      | _ => pure none
    | _ => pure none

/-- Corrupted-party-`0` password-extraction environment (`C = {0}`). -/
@[expose] public def pakeExtractEnv (rounds : ℕ → ℕ) (samplePwd : ℕ → ProbComp (List Bool))
    (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key) :
    Environment 2 PAKEInput (PAKEOutput Key) (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg)) := fun κ _ => do
  let pw ← ProbOracleComp.sample (samplePwd κ)
  let _ ← queryParty 1 (.newSession sid pw)
  let stS ← ProbOracleComp.sample (S₁ κ {1}).init
  return decide ((← pakeExtractLoop sid S₁ κ (rounds κ) stS false) = some pw)

private theorem isQueryBounded_pakeMatchLoop (prot : PlainPAKEProtocol State0 State1 Msg Key)
    {κ pStep : ℕ} (hStep : ∀ t st m, (prot.step1 κ t st m).IsQueryBounded pStep) :
    ∀ rem t st₁, OracleComp.IsQueryBounded (pakeMatchLoop prot κ rem t st₁) (rem * (pStep + 2))
  | 0, _, _ => .pure _ _
  | rem + 1, t, st₁ => by
    rw [pakeMatchLoop, show (rem + 1) * (pStep + 2) = 1 + (pStep + (1 + rem * (pStep + 2))) by
      rw [Nat.succ_mul]
      omega]
    refine (OracleComp.IsCostBounded.query _).bind fun r₀ => ?_
    rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try exact .pure _ _
    exact (Machine.isQueryBounded_sample (hStep t st₁ m₀)).bind fun y =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        isQueryBounded_pakeMatchLoop prot hStep rem (t + 1) y.2

/-- Total-call budget of `pakeMatchEnv`. -/
public theorem isQueryBounded_pakeMatchEnv [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    {samplePwd : ℕ → ProbComp (List Bool)} {sid : PAKESessionId} {κ pPwd pInit pStep pFin : ℕ}
    (hPwd : (samplePwd κ).IsQueryBounded pPwd)
    (hInit : ∀ pw, (prot.init1 κ sid pw).IsQueryBounded pInit)
    (hStep : ∀ t st m, (prot.step1 κ t st m).IsQueryBounded pStep)
    (hFin : ∀ st, (prot.finish1 κ st).IsQueryBounded pFin) (z : List Bool) :
    OracleComp.IsQueryBounded (pakeMatchEnv prot samplePwd sid κ z)
      (pPwd + pInit + pFin + prot.rounds κ * (pStep + 2) + 2) := by
  rw [pakeMatchEnv, show pPwd + pInit + pFin + prot.rounds κ * (pStep + 2) + 2 =
      pPwd + (1 + (pInit + (prot.rounds κ * (pStep + 2) + (1 + pFin)))) by omega]
  refine (Machine.isQueryBounded_sample hPwd).bind fun pw =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (Machine.isQueryBounded_sample (hInit pw)).bind fun st₁ =>
        (isQueryBounded_pakeMatchLoop prot hStep (prot.rounds κ) 0 st₁).bind fun
          | none => .pure _ _
          | some st₁' => (OracleComp.IsCostBounded.query _).bind fun _ =>
              (Machine.isQueryBounded_sample (hFin st₁')).bind_pure

/-- Polynomial total-call budget for `pakeMatchEnv` when `prot.rounds k <= pR.eval k`. -/
public theorem pakeMatchEnv_polyBounded [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    {pR : Polynomial ℕ} (hR : ∀ κ, prot.rounds κ ≤ pR.eval κ)
    {samplePwd : ℕ → ProbComp (List Bool)} {sid : PAKESessionId} {pPwd pL : Polynomial ℕ}
    (hPwd : ∀ κ, (samplePwd κ).IsQueryBounded (pPwd.eval κ))
    (hL : ∀ κ, prot.Party1Bounded κ (pL.eval κ)) :
    (pakeMatchEnv prot samplePwd sid).PolyBounded
      (pPwd + pL + pL + pR * (pL + 2) + 2) := fun κ z =>
  (isQueryBounded_pakeMatchEnv prot (hPwd κ) (fun pw => (hL κ).1 sid pw)
    (hL κ).2.1 (hL κ).2.2 z).mono (by
      have := Nat.mul_le_mul_right (pL.eval κ + 2) (hR κ)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
      omega)

private theorem isExtQueryBounded_pakeMatchLoop (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) : ∀ rem t st₁,
      ProbOracleComp.IsQueryBounded (pakeMatchLoop prot κ rem t st₁) (2 * rem)
  | 0, _, _ => .pure _ _
  | rem + 1, t, st₁ => by
    rw [pakeMatchLoop, show 2 * (rem + 1) = 1 + (0 + (1 + 2 * rem)) by omega]
    refine (OracleComp.IsCostBounded.query _).bind fun r₀ => ?_
    rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try exact .pure _ _
    exact (ProbOracleComp.IsQueryBounded.sample _).bind fun y =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        isExtQueryBounded_pakeMatchLoop prot κ rem (t + 1) y.2

/-- External-query budget `2 * prot.rounds k + 2` of `pakeMatchEnv`. -/
public theorem isExtQueryBounded_pakeMatchEnv [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (pakeMatchEnv prot samplePwd sid κ z)
      (2 * prot.rounds κ + 2) := by
  rw [pakeMatchEnv, show 2 * prot.rounds κ + 2 =
      0 + (1 + (0 + (2 * prot.rounds κ + (1 + 0)))) by omega]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.sample _).bind fun st₁ =>
        (isExtQueryBounded_pakeMatchLoop prot κ (prot.rounds κ) 0 st₁).bind fun
          | none => .pure _ _
          | some _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
              (ProbOracleComp.IsQueryBounded.sample _).bind_pure

private theorem isQueryBounded_pakeExtractLoop (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key)
    {κ tS : ℕ} (hS : (S₁ κ {1}).IsBounded tS) : ∀ rem stS comp,
      OracleComp.IsQueryBounded (pakeExtractLoop sid S₁ κ rem stS comp) (rem * (2 * tS + 2))
  | 0, _, _ => .pure _ _
  | rem + 1, stS, comp => by
    rw [pakeExtractLoop, show (rem + 1) * (2 * tS + 2) =
        tS + (1 + (1 + (tS + rem * (2 * tS + 2)))) by
      rw [Nat.succ_mul]
      omega]
    refine (Machine.isQueryBounded_sample
      (isQueryBounded_runUntilTestPwd sid (hS.2 (.inr .readMsg0) stS) comp)).bind fun
      | .inl _ => .pure _ _
      | .inr ((r₀, stS'), comp') => by
        rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try exact .pure _ _
        refine (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun r₁ => ?_
        rcases r₁ with _ | ⟨_ | (_ | m₁) | _⟩ <;> try exact .pure _ _
        exact (Machine.isQueryBounded_sample
          (isQueryBounded_runUntilTestPwd sid (hS.2 (.inr (.deliverTo0 m₁)) stS') comp')).bind fun
            | .inl _ => .pure _ _
            | .inr ((_, stS''), comp'') =>
              isQueryBounded_pakeExtractLoop sid S₁ hS rem stS'' comp''

/-- Total-call budget of `pakeExtractEnv`. -/
public theorem isQueryBounded_pakeExtractEnv (rounds : ℕ → ℕ)
    {samplePwd : ℕ → ProbComp (List Bool)} (sid : PAKESessionId)
    {S₁ : PlainPAKESim Msg Key} {κ pPwd tS : ℕ}
    (hPwd : (samplePwd κ).IsQueryBounded pPwd) (hS : (S₁ κ {1}).IsBounded tS) (z : List Bool) :
    OracleComp.IsQueryBounded (pakeExtractEnv rounds samplePwd sid S₁ κ z)
      (pPwd + tS + 1 + rounds κ * (2 * tS + 2)) := by
  rw [pakeExtractEnv, show pPwd + tS + 1 + rounds κ * (2 * tS + 2) =
      pPwd + (1 + (tS + rounds κ * (2 * tS + 2))) by omega]
  exact (Machine.isQueryBounded_sample hPwd).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (Machine.isQueryBounded_sample hS.1).bind fun stS =>
        (isQueryBounded_pakeExtractLoop sid S₁ hS (rounds κ) stS false).bind_pure

/-- Polynomial total-call budget for `pakeExtractEnv` when `rounds k <= pR.eval k`. -/
public theorem pakeExtractEnv_polyBounded {rounds : ℕ → ℕ}
    {pR : Polynomial ℕ} (hR : ∀ κ, rounds κ ≤ pR.eval κ)
    {samplePwd : ℕ → ProbComp (List Bool)} (sid : PAKESessionId)
    {S₁ : PlainPAKESim Msg Key} {pPwd pS : Polynomial ℕ}
    (hPwd : ∀ κ, (samplePwd κ).IsQueryBounded (pPwd.eval κ))
    (hS : ∀ κ, (S₁ κ {1}).IsBounded (pS.eval κ)) :
    (pakeExtractEnv rounds samplePwd sid S₁).PolyBounded
      (pPwd + pS + 1 + pR * (2 * pS + 2)) := fun κ z =>
  (isQueryBounded_pakeExtractEnv rounds sid (hPwd κ) (hS κ) z).mono (by
    have := Nat.mul_le_mul_right (2 * pS.eval κ + 2) (hR κ)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]
    omega)

private theorem isExtQueryBounded_pakeExtractLoop (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key)
    (κ : ℕ) : ∀ rem stS comp,
      ProbOracleComp.IsQueryBounded (pakeExtractLoop sid S₁ κ rem stS comp) (2 * rem)
  | 0, _, _ => .pure _ _
  | rem + 1, stS, comp => by
    rw [pakeExtractLoop, show 2 * (rem + 1) = 0 + (1 + (1 + (0 + 2 * rem))) by omega]
    refine (ProbOracleComp.IsQueryBounded.sample _).bind fun
      | .inl _ => .pure _ _
      | .inr ((r₀, stS'), comp') => by
        rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try exact .pure _ _
        refine (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun r₁ => ?_
        rcases r₁ with _ | ⟨_ | (_ | m₁) | _⟩ <;> try exact .pure _ _
        exact (ProbOracleComp.IsQueryBounded.sample _).bind fun
          | .inl _ => .pure _ _
          | .inr ((_, stS''), comp'') =>
            isExtQueryBounded_pakeExtractLoop sid S₁ κ rem stS'' comp''

/-- External-query budget `2 * rounds k + 1` of `pakeExtractEnv`. -/
public theorem isExtQueryBounded_pakeExtractEnv (rounds : ℕ → ℕ)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId)
    (S₁ : PlainPAKESim Msg Key) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (pakeExtractEnv rounds samplePwd sid S₁ κ z)
      (2 * rounds κ + 1) := by
  rw [pakeExtractEnv, show 2 * rounds κ + 1 = 0 + (1 + (0 + 2 * rounds κ)) by omega]
  exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.sample _).bind fun stS =>
        (isExtQueryBounded_pakeExtractLoop sid S₁ κ (rounds κ) stS false).bind_pure

end Environments

end Cslib.Crypto.Protocols.UC.PAKE
