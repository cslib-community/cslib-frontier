/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.IdealBounds
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind

/-!
# Plain-Model Impossibility and Quantitative Trade-Off for UC PAKE (`fpake`)

This module proves concrete quantitative trade-offs and asymptotic impossibility for realizing the
ideal two-party symmetric password-authenticated key exchange functionality `fpake`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/PAKE.lean`) by a plain-model, finite-round,
two-party protocol without trusted setup (no CRS, no random oracle, no PKI). The ideal-side
pre-guess view, `noGuess1` coupling, and `2 * epsPwd` single-online-guess secrecy bound live in and
are re-exported from `CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.IdealBounds`.

## Proof overview

The argument adapts the simulator-embedding technique of [CanettiFischlin2001] to `fpake`'s
single-online-guess semantics:

1. **Corrupted-party-`1` matching environment (`C = {1}`, `pakeMatchEnv`):** samples
   `pw <- samplePwd k`, starts honest party `0` on `(sid, pw)`, emulates honest party `1` across
   `rounds k` alternating exchanges, and accepts iff honest party `0` outputs the same key
   `some (.key k)` that party `1` computed. Real execution equals `prot.acceptProb samplePwd sid k`
   (`eval_exec_real_pakeMatchEnv`); ideal execution with simulator `S1` is bounded by real `C = {0}`
   `pakeExtractEnv` success plus `epsKey` (`succProbability_exec_fpake_pakeMatchEnv_le`).
2. **Corrupted-party-`0` extraction environment (`C = {0}`, `pakeExtractEnv`):** samples
   `pw <- samplePwd k`, starts honest party `1` on `(sid, pw)`, and embeds `S1 k {1}` against honest
   party `1` and `fpakePreGuessStep sid`, halting on `S1`'s first unclosed `testPwd sid 0 g` and
   outputting `decide (g = pw)`. Ideal execution against any simulator `S0` (even unbounded in calls
   and local computation) is bounded by `2 * epsPwd` (`fpake_single_guess_secrecy_corrupt0`).

Combining both gives `acceptProb <= 2 * epsPwd + epsKey + adv1 + adv0`
(`acceptProb_le_two_pwd_add_key_add_advantage`), yielding concrete and asymptotic refutations
(`acceptProb_le_of_indistinguishableWithin`, `not_emulatesDummyWithin_fpake`,
`not_realizesWithin_fpake`, `not_realizes_fpake`, `not_realizes_fpakeUniform`,
`not_realizes_fpakeUniform_of_perfectlyComplete`).

## Model and scope

All definitions and theorems are original library adaptations (`sources := []`; no literal
correspondence to a published theorem is claimed) in `cslib-frontier`'s statistical,
unbounded-local-computation, static-corruption, call-bounded, pull-based UC port model:

* **Unbounded local computation and `testPwd` extraction:** `IsBounded`, `IsQueryBounded`, and
  `PolyBounded` count oracle queries and private random draws only, not Turing-machine runtime.
  Because `pakeExtractEnv` executes `S1` itself inside the `C = {0}` environment, even an
  unbounded-local-computation `S1` that extracts `pw` straight-line via `testPwd` violates
  `fpake`'s `2 * epsPwd` single-guess secrecy bound in `C = {0}` (even against unbounded `S0`).
* **Static simulator choice:** `Realizes` fixes `S k C` before the environment is chosen; the proof
  uses `S1 = S . {1}` and `S0 = S . {0}`. Environment-dependent simulators and computational PPT
  UC PAKE impossibility are not covered here.
* **Protocol class (`PlainPAKEProtocol`):** covers two-party, finite-round (`rounds k`
  alternating `0 -> 1`, `1 -> 0` exchanges; `1`-first protocols fit by taking `0`'s leading
  message to be dummy), write-once, pull-based plain-model protocols without setup. Adaptive
  schedules and multi-session-correlated protocols are not modeled.
* **Single session against multi-session `fpake`:** the distinguishing environments open one
  session `sid`, which suffices to refute realizing full multi-session `fpake`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKENetQ`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKENetR`,
  `Cslib.Crypto.Protocols.UC.PAKE.PAKEP0State`,
  `Cslib.Crypto.Protocols.UC.PAKE.PAKEP1State`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKESim`.
* `Cslib.Crypto.Protocols.UC.PAKE.honestPAKEEnv`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeMatchEnv`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeExtractEnv`
  (plus `fpakePreGuessStep`, `runUntilTestPwd`, `pakeGuessEnv` re-exported from `IdealBounds`).

## Main results

* `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.toProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.PAKE.PlainPAKEProtocol.toProtocol_polyBounded`.
* `Cslib.Crypto.Protocols.UC.PAKE.eval_exec_honestPAKEEnv`,
  `Cslib.Crypto.Protocols.UC.PAKE.eval_exec_real_pakeMatchEnv`.
* `Cslib.Crypto.Protocols.UC.PAKE.isQueryBounded_pakeMatchEnv`,
  `Cslib.Crypto.Protocols.UC.PAKE.isExtQueryBounded_pakeMatchEnv`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeMatchEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKE.isQueryBounded_pakeExtractEnv`,
  `Cslib.Crypto.Protocols.UC.PAKE.isExtQueryBounded_pakeExtractEnv`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeExtractEnv_polyBounded`.
* `Cslib.Crypto.Protocols.UC.PAKE.succProbability_exec_fpake_pakeMatchEnv_le`,
  `Cslib.Crypto.Protocols.UC.PAKE.fpake_single_guess_secrecy_corrupt0` (from `IdealBounds`).
* `Cslib.Crypto.Protocols.UC.PAKE.acceptProb_le_two_pwd_add_key_add_advantage`,
  `Cslib.Crypto.Protocols.UC.PAKE.acceptProb_le_of_indistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.PAKE.not_emulatesDummyWithin_fpake`,
  `Cslib.Crypto.Protocols.UC.PAKE.not_realizesWithin_fpake`,
  `Cslib.Crypto.Protocols.UC.PAKE.not_realizes_fpake`,
  `Cslib.Crypto.Protocols.UC.PAKE.not_realizes_fpakeUniform`,
  `Cslib.Crypto.Protocols.UC.PAKE.not_realizes_fpakeUniform_of_perfectlyComplete`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]:
  corrupted-party simulator-embedding technique (background context).
* Mathematical background context (locator not verified): R. Canetti, S. Halevi, J. Katz,
  Y. Lindell, and P. MacKenzie, *Universally Composable Password-Based Key Exchange*
  (EUROCRYPT 2005).
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKE

open Polynomial Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### 1. Plain-model finite-round PAKE protocol interface -/

/-- Network queries for a plain-model two-party alternating-message PAKE protocol. -/
inductive PlainPAKENetQ (Msg : Type) : Type
  | readMsg0
  | deliverTo1 (m : Msg)
  | readMsg1
  | deliverTo0 (m : Msg)
  deriving DecidableEq, Repr

/-- Network replies for a plain-model two-party alternating-message PAKE protocol. -/
inductive PlainPAKENetR (Msg : Type) : Type
  | msg0 (m : Option Msg)
  | msg1 (m : Option Msg)
  | ack
  deriving DecidableEq, Repr

/-- Local state of party `0` in a `PlainPAKEProtocol`. -/
inductive PAKEP0State (State0 Msg Key : Type) : Type
  | idle
  | sending (sid : PAKESessionId) (t : ℕ) (m : Msg) (st : State0)
  | done (sid : PAKESessionId) (k : Option Key)
  deriving DecidableEq, Repr

/-- Local state of party `1` in a `PlainPAKEProtocol`. -/
inductive PAKEP1State (State1 Msg Key : Type) : Type
  | idle
  | waiting (sid : PAKESessionId) (t : ℕ) (out : Option Msg) (st : State1)
  | done (sid : PAKESessionId) (out : Option Msg) (k : Option Key)
  deriving DecidableEq, Repr

/-- Plain-model two-party finite-round symmetric PAKE protocol without trusted setup. -/
structure PlainPAKEProtocol (State0 State1 Msg Key : Type) : Type where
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
abbrev PlainPAKESim (Msg Key : Type) : Type 1 :=
  Adversary 2 (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
    (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))
    (RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (RoutedNetR (PAKEOutput Key) PAKEBackR)

section ProtocolDef
variable {State0 State1 Msg Key : Type}

/-- Advance party `0` at round `t` (send next message or finish). -/
@[expose] def PlainPAKEProtocol.startRound0 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (sid : PAKESessionId) (t : ℕ) (st : State0) : ProbComp (PAKEP0State State0 Msg Key) :=
  if t < prot.rounds κ then do
    let (m, st') ← prot.send0 κ t st
    return .sending sid t m st'
  else do
    let k ← prot.finish0 κ st
    return .done sid k

/-- Party-port transition of `prot.toProtocol`. -/
@[expose] def PlainPAKEProtocol.handleInput (prot : PlainPAKEProtocol State0 State1 Msg Key)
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
@[expose] def PlainPAKEProtocol.handleNet (prot : PlainPAKEProtocol State0 State1 Msg Key)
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
@[expose] def PlainPAKEProtocol.toProtocol (prot : PlainPAKEProtocol State0 State1 Msg Key) :
    Protocol 2 PAKEInput (PAKEOutput Key) (PlainPAKENetQ Msg) (PlainPAKENetR Msg) :=
  fun κ _ => {
    State := PAKEP0State State0 Msg Key × PAKEP1State State1 Msg Key
    init := pure (.idle, .idle)
    handle
      | .inl (i, x), s => ProbOracleComp.sample (prot.handleInput κ i x s)
      | .inr q, s => ProbOracleComp.sample (prot.handleNet κ q s) }

/-- Uniform per-algorithm call-budget predicate for `prot` at `k`. -/
@[expose] def PlainPAKEProtocol.LocalBounded (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ B : ℕ) : Prop :=
  (∀ sid pw, (prot.init0 κ sid pw).IsQueryBounded B) ∧
  (∀ sid pw, (prot.init1 κ sid pw).IsQueryBounded B) ∧
  (∀ t st, (prot.send0 κ t st).IsQueryBounded B) ∧
  (∀ t st m, (prot.step1 κ t st m).IsQueryBounded B) ∧
  (∀ t st m, (prot.recv0 κ t st m).IsQueryBounded B) ∧
  (∀ st, (prot.finish0 κ st).IsQueryBounded B) ∧
  (∀ st, (prot.finish1 κ st).IsQueryBounded B)

private theorem startRound0_isQueryBounded (prot : PlainPAKEProtocol State0 State1 Msg Key)
    {κ B : ℕ} (hB : prot.LocalBounded κ B) (sid : PAKESessionId) (t : ℕ) (st : State0) :
    (prot.startRound0 κ sid t st).IsQueryBounded B := by
  dsimp only [PlainPAKEProtocol.startRound0]; split_ifs
  · exact (hB.2.2.1 t st).bind_pure
  · exact (hB.2.2.2.2.2.1 st).bind_pure

/-- `prot.toProtocol k C` has per-activation call budget `2 * B` when `prot.LocalBounded k B`. -/
theorem PlainPAKEProtocol.toProtocol_isBounded (prot : PlainPAKEProtocol State0 State1 Msg Key)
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
      | poll sid =>
        cases p₀ <;> (simp only [PlainPAKEProtocol.handleInput]; exact .pure _ _)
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
      | poll sid =>
        cases p₁ <;> (simp only [PlainPAKEProtocol.handleInput]; exact .pure _ _)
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
theorem PlainPAKEProtocol.toProtocol_polyBounded (prot : PlainPAKEProtocol State0 State1 Msg Key)
    {pB : Polynomial ℕ} (hB : ∀ κ, prot.LocalBounded κ (pB.eval κ)) :
    prot.toProtocol.PolyBounded (2 * pB) := fun κ C => by
  simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat] using prot.toProtocol_isBounded (hB κ) C

/-- Run `rem` remaining alternating exchanges starting at exchange index `t`. -/
@[expose] def PlainPAKEProtocol.honestLoop (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) : ℕ → ℕ → State0 → State1 → ProbComp (State0 × State1)
  | 0, _, st₀, st₁ => pure (st₀, st₁)
  | rem + 1, t, st₀, st₁ => do
    let (m₀, st₀') ← prot.send0 κ t st₀
    let (m₁, st₁') ← prot.step1 κ t st₁ m₀
    let st₀'' ← prot.recv0 κ t st₀' m₁
    prot.honestLoop κ rem (t + 1) st₀'' st₁'

/-- Honest key-agreement game for `prot` on `(samplePwd, sid)`. -/
@[expose] noncomputable def PlainPAKEProtocol.acceptGame [DecidableEq Key]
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
@[expose] noncomputable def PlainPAKEProtocol.acceptProb [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) (κ : ℕ) : ℝ≥0 :=
  Game.succProbability (prot.acceptGame samplePwd sid κ)

/-- Perfect key-agreement completeness of `prot` on `(samplePwd, sid)`. -/
@[expose] def PlainPAKEProtocol.PerfectlyComplete [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) : Prop :=
  ∀ κ, prot.acceptProb samplePwd sid κ = 1

end ProtocolDef

/-! ### 2. Distinguishing environments and call budgets -/

section Environments
variable {State0 State1 Msg Key : Type}

/-- Relay `rem` exchanges of honest party `1` inside `pakeMatchEnv`. -/
@[expose] def pakeMatchLoop (prot : PlainPAKEProtocol State0 State1 Msg Key) (κ : ℕ) :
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
@[expose] def pakeMatchEnv [DecidableEq Key] (prot : PlainPAKEProtocol State0 State1 Msg Key)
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
@[expose] def honestPAKEEnvLoop (Msg Key : Type) :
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
@[expose] def honestPAKEEnv [DecidableEq Key] (prot : PlainPAKEProtocol State0 State1 Msg Key)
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
@[expose] def pakeExtractLoop (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) :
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
@[expose] def pakeExtractEnv (rounds : ℕ → ℕ) (samplePwd : ℕ → ProbComp (List Bool))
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
      rw [Nat.succ_mul]; omega]
    refine (OracleComp.IsCostBounded.query _).bind fun r₀ => ?_
    rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try exact .pure _ _
    exact (Machine.isQueryBounded_sample (hStep t st₁ m₀)).bind fun y =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        isQueryBounded_pakeMatchLoop prot hStep rem (t + 1) y.2

/-- Total-call budget of `pakeMatchEnv`. -/
theorem isQueryBounded_pakeMatchEnv [DecidableEq Key]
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

/-- Polynomial total-call budget for `pakeMatchEnv` when `prot.rounds k <= R`. -/
theorem pakeMatchEnv_polyBounded [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key) {R : ℕ} (hR : ∀ κ, prot.rounds κ ≤ R)
    {samplePwd : ℕ → ProbComp (List Bool)} {sid : PAKESessionId} {pPwd pL : Polynomial ℕ}
    (hPwd : ∀ κ, (samplePwd κ).IsQueryBounded (pPwd.eval κ))
    (hL : ∀ κ, prot.LocalBounded κ (pL.eval κ)) :
    (pakeMatchEnv prot samplePwd sid).PolyBounded
      (pPwd + pL + pL + Polynomial.C R * (pL + 2) + 2) := fun κ z =>
  (isQueryBounded_pakeMatchEnv prot (hPwd κ) (fun pw => (hL κ).2.1 sid pw)
    (hL κ).2.2.2.1 (hL κ).2.2.2.2.2.2 z).mono (by
      have := Nat.mul_le_mul_right (pL.eval κ + 2) (hR κ)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat]
      omega)

private theorem isExtQueryBounded_sample {ι : Type} {I : ι → Type} {α : Type}
    (program : ProbComp α) :
    ProbOracleComp.IsQueryBounded (ProbOracleComp.sample (spec := I) program) 0 := by
  induction program using OracleComp.induction with
  | pure _ => exact .pure _ _
  | query_bind n cont ih =>
    rw [show ProbOracleComp.sample (spec := I) (PFunctor.FreeM.bind (OracleComp.query n) cont) =
        PFunctor.FreeM.liftBind (Sum.inl n) (fun r => ProbOracleComp.sample (cont r)) from by
      change ProbOracleComp.sample (ProbComp.unifFin n >>= cont) = _
      rw [ProbOracleComp.sample_bind, ProbOracleComp.sample_unifFin]; rfl]
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.le_refl 0, fun r => ih r⟩

private theorem isExtQueryBounded_pakeMatchLoop (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) : ∀ rem t st₁,
      ProbOracleComp.IsQueryBounded (pakeMatchLoop prot κ rem t st₁) (2 * rem)
  | 0, _, _ => .pure _ _
  | rem + 1, t, st₁ => by
    rw [pakeMatchLoop, show 2 * (rem + 1) = 1 + (0 + (1 + 2 * rem)) by omega]
    refine (OracleComp.IsCostBounded.query _).bind fun r₀ => ?_
    rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try exact .pure _ _
    exact (isExtQueryBounded_sample _).bind fun y =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        isExtQueryBounded_pakeMatchLoop prot κ rem (t + 1) y.2

/-- External-query budget `2 * prot.rounds k + 2` of `pakeMatchEnv`. -/
theorem isExtQueryBounded_pakeMatchEnv [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (pakeMatchEnv prot samplePwd sid κ z)
      (2 * prot.rounds κ + 2) := by
  rw [pakeMatchEnv, show 2 * prot.rounds κ + 2 =
      0 + (1 + (0 + (2 * prot.rounds κ + (1 + 0)))) by omega]
  refine (isExtQueryBounded_sample _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (isExtQueryBounded_sample _).bind fun st₁ =>
        (isExtQueryBounded_pakeMatchLoop prot κ (prot.rounds κ) 0 st₁).bind fun
          | none => .pure _ _
          | some _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
              (isExtQueryBounded_sample _).bind_pure

private theorem isQueryBounded_pakeExtractLoop (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key)
    {κ tS : ℕ} (hS : (S₁ κ {1}).IsBounded tS) : ∀ rem stS comp,
      OracleComp.IsQueryBounded (pakeExtractLoop sid S₁ κ rem stS comp) (rem * (2 * tS + 2))
  | 0, _, _ => .pure _ _
  | rem + 1, stS, comp => by
    rw [pakeExtractLoop, show (rem + 1) * (2 * tS + 2) =
        tS + (1 + (1 + (tS + rem * (2 * tS + 2)))) by rw [Nat.succ_mul]; omega]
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
theorem isQueryBounded_pakeExtractEnv (rounds : ℕ → ℕ)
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

/-- Polynomial total-call budget for `pakeExtractEnv` when `rounds k <= R`. -/
theorem pakeExtractEnv_polyBounded {rounds : ℕ → ℕ} {R : ℕ} (hR : ∀ κ, rounds κ ≤ R)
    {samplePwd : ℕ → ProbComp (List Bool)} (sid : PAKESessionId)
    {S₁ : PlainPAKESim Msg Key} {pPwd pS : Polynomial ℕ}
    (hPwd : ∀ κ, (samplePwd κ).IsQueryBounded (pPwd.eval κ))
    (hS : ∀ κ, (S₁ κ {1}).IsBounded (pS.eval κ)) :
    (pakeExtractEnv rounds samplePwd sid S₁).PolyBounded
      (pPwd + pS + 1 + Polynomial.C R * (2 * pS + 2)) := fun κ z =>
  (isQueryBounded_pakeExtractEnv rounds sid (hPwd κ) (hS κ) z).mono (by
    have := Nat.mul_le_mul_right (2 * pS.eval κ + 2) (hR κ)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    omega)

private theorem isExtQueryBounded_pakeExtractLoop (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key)
    (κ : ℕ) : ∀ rem stS comp,
      ProbOracleComp.IsQueryBounded (pakeExtractLoop sid S₁ κ rem stS comp) (2 * rem)
  | 0, _, _ => .pure _ _
  | rem + 1, stS, comp => by
    rw [pakeExtractLoop, show 2 * (rem + 1) = 0 + (1 + (1 + (0 + 2 * rem))) by omega]
    refine (isExtQueryBounded_sample _).bind fun
      | .inl _ => .pure _ _
      | .inr ((r₀, stS'), comp') => by
        rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try exact .pure _ _
        refine (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun r₁ => ?_
        rcases r₁ with _ | ⟨_ | (_ | m₁) | _⟩ <;> try exact .pure _ _
        exact (isExtQueryBounded_sample _).bind fun
          | .inl _ => .pure _ _
          | .inr ((_, stS''), comp'') =>
            isExtQueryBounded_pakeExtractLoop sid S₁ κ rem stS'' comp''

/-- External-query budget `2 * rounds k + 1` of `pakeExtractEnv`. -/
theorem isExtQueryBounded_pakeExtractEnv (rounds : ℕ → ℕ)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId)
    (S₁ : PlainPAKESim Msg Key) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (pakeExtractEnv rounds samplePwd sid S₁ κ z)
      (2 * rounds κ + 1) := by
  rw [pakeExtractEnv, show 2 * rounds κ + 1 = 0 + (1 + (0 + 2 * rounds κ)) by omega]
  exact (isExtQueryBounded_sample _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (isExtQueryBounded_sample _).bind fun stS =>
        (isExtQueryBounded_pakeExtractLoop sid S₁ κ (rounds κ) stS false).bind_pure

end Environments

/-! ### 3. Exact real-world execution laws (`C = empty` and `C = {1}`) -/

section RealExec
variable {State0 State1 Msg Key : Type}

private theorem handle_prot_newSession0 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (sid : PAKESessionId) (pw : List Bool)
    (s₂ : PAKEP1State State1 Msg Key) :
    ((corruptRouter C (prot.toProtocol κ C)).handle (.inl (0, .newSession sid pw))).run
      ((.idle, s₂) : (corruptRouter C (prot.toProtocol κ C)).State) =
      (fun p₀ => (none, ((p₀, s₂) : (corruptRouter C (prot.toProtocol κ C)).State))) <$>
        ProbOracleComp.sample (prot.init0 κ sid pw >>= prot.startRound0 κ sid 0) := by
  uc_norm [corruptRouter_handle_inl_of_notMem C _ h0, PlainPAKEProtocol.toProtocol,
    PlainPAKEProtocol.handleInput, StateT.run, bind_pure_comp]

private theorem handle_prot_newSession1 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (sid : PAKESessionId) (pw : List Bool)
    (s₁ : PAKEP0State State0 Msg Key) :
    ((corruptRouter C (prot.toProtocol κ C)).handle (.inl (1, .newSession sid pw))).run
      ((s₁, .idle) : (corruptRouter C (prot.toProtocol κ C)).State) =
      (fun p₁ => (none, ((s₁, p₁) : (corruptRouter C (prot.toProtocol κ C)).State))) <$>
        ProbOracleComp.sample (prot.init1 κ sid pw >>= fun st₁ =>
          if 0 < prot.rounds κ then pure (.waiting sid 0 none st₁)
          else (fun k => .done sid none k) <$> prot.finish1 κ st₁) := by
  rw [corruptRouter_handle_inl_of_notMem C _ h1]
  simp only [PlainPAKEProtocol.toProtocol, PlainPAKEProtocol.handleInput, StateT.run,
    ProbOracleComp.sample_bind, map_bind]
  refine congrArg (fun k => ProbOracleComp.sample (prot.init1 κ sid pw) >>= k) (funext fun _ => ?_)
  split_ifs
  · simp only [ProbOracleComp.sample_pure, map_pure]
  · simp only [map_eq_bind_pure_comp, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
      bind_assoc, pure_bind, Function.comp_def]

private theorem handle_prot_deliverTo0 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (t : ℕ) (m m₁ : Msg) (st₀ : State0)
    (s₂ : PAKEP1State State1 Msg Key) :
    ((corruptRouter C (prot.toProtocol κ C)).handle (.inr (.inr (.deliverTo0 m₁)))).run
      ((.sending sid t m st₀, s₂) : (corruptRouter C (prot.toProtocol κ C)).State) =
      (fun p₀ => (.inr .ack, ((p₀, s₂) : (corruptRouter C (prot.toProtocol κ C)).State))) <$>
        ProbOracleComp.sample (prot.recv0 κ t st₀ m₁ >>= prot.startRound0 κ sid (t + 1)) := by
  rw [corruptRouter_handle_inr_inr]
  refine (show (((prot.toProtocol κ C).handle (.inr (.deliverTo0 m₁))).run
      (.sending sid t m st₀, s₂) >>= fun p => pure (Sum.inr p.1, p.2)) = _ from ?_)
  rw [map_eq_bind_pure_comp]
  simp only [PlainPAKEProtocol.toProtocol, PlainPAKEProtocol.handleNet, StateT.run,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind,
    Function.comp_def]

private theorem handle_prot_deliverTo1 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (C : Finset (Fin 2)) (s₁ : PAKEP0State State0 Msg Key) (sid : PAKESessionId)
    (t : ℕ) (out : Option Msg) (st₁ : State1) (m₀ : Msg) :
    ((corruptRouter C (prot.toProtocol κ C)).handle (.inr (.inr (.deliverTo1 m₀)))).run
      ((s₁, .waiting sid t out st₁) : (corruptRouter C (prot.toProtocol κ C)).State) =
      (fun p₁ => (.inr .ack, ((s₁, p₁) : (corruptRouter C (prot.toProtocol κ C)).State))) <$>
        ProbOracleComp.sample (prot.step1 κ t st₁ m₀ >>= fun y =>
          if t + 1 < prot.rounds κ then pure (.waiting sid (t + 1) (some y.1) y.2)
          else (fun k => .done sid (some y.1) k) <$> prot.finish1 κ y.2) := by
  rw [corruptRouter_handle_inr_inr]
  refine (show (((prot.toProtocol κ C).handle (.inr (.deliverTo1 m₀))).run
      (s₁, .waiting sid t out st₁) >>= fun p => pure (Sum.inr p.1, p.2)) = _ from ?_)
  rw [map_eq_bind_pure_comp]
  simp only [PlainPAKEProtocol.toProtocol, PlainPAKEProtocol.handleNet, StateT.run,
    ProbOracleComp.sample_bind, bind_assoc, Function.comp_def]
  refine congrArg (fun k => ProbOracleComp.sample (prot.step1 κ t st₁ m₀) >>= k)
    (funext fun _ => ?_)
  split_ifs <;> simp only [ProbOracleComp.sample_pure, ProbOracleComp.sample_bind,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private theorem handle_prot_poll0 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (sid : PAKESessionId) (k : Option Key)
    (s₂ : PAKEP1State State1 Msg Key) :
    ((corruptRouter C (prot.toProtocol κ C)).handle (.inl (0, .poll sid))).run
      ((.done sid k, s₂) : (corruptRouter C (prot.toProtocol κ C)).State) =
      pure (k.map .key, ((.done sid k, s₂) : (corruptRouter C (prot.toProtocol κ C)).State)) := by
  uc_norm [corruptRouter_handle_inl_of_notMem C _ h0, PlainPAKEProtocol.toProtocol,
    PlainPAKEProtocol.handleInput, StateT.run]

private theorem handle_prot_poll1 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (s₁ : PAKEP0State State0 Msg Key)
    (sid : PAKESessionId) (out : Option Msg) (k : Option Key) :
    ((corruptRouter C (prot.toProtocol κ C)).handle (.inl (1, .poll sid))).run
      ((s₁, .done sid out k) : (corruptRouter C (prot.toProtocol κ C)).State) =
      pure (k.map .key,
        ((s₁, .done sid out k) : (corruptRouter C (prot.toProtocol κ C)).State)) := by
  uc_norm [corruptRouter_handle_inl_of_notMem C _ h1, PlainPAKEProtocol.toProtocol,
    PlainPAKEProtocol.handleInput, StateT.run]

private theorem eval_pakeMatchLoop_runFrom [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (sid : PAKESessionId) (κ : ℕ) :
    ∀ rem t (st₀ : State0) (st₁ : State1) (s₂ : PAKEP1State State1 Msg Key),
      t + rem = prot.rounds κ →
      ((prot.startRound0 κ sid t st₀).eval.bind fun p₀ =>
        (Prod.fst <$> Machine.closeProgram
          ((corruptRouter {1} (prot.toProtocol κ {1})).runFrom
            (do
              match ← pakeMatchLoop prot κ rem t st₁ with
              | some st₁' =>
                let out₀ ← queryParty 0 (.poll sid)
                let k₁? ← ProbOracleComp.sample (prot.finish1 κ st₁')
                return match k₁?, out₀ with
                  | some k₁, some (.key k₀) => decide (k₀ = k₁) | _, _ => false
              | none => return false)
            ((p₀, s₂) : (corruptRouter {1} (prot.toProtocol κ {1})).State))).eval) =
      (do
        let (st₀', st₁') ← prot.honestLoop κ rem t st₀ st₁
        let k₀ ← prot.finish0 κ st₀'
        let k₁ ← prot.finish1 κ st₁'
        return match k₁, k₀ with | some b, some a => decide (a = b) | _, _ => false).eval
  | 0, t, st₀, st₁, s₂, htr => by
    uc_norm [PlainPAKEProtocol.startRound0, show ¬ (t < prot.rounds κ) by omega, ↓reduceIte,
      pakeMatchLoop, PlainPAKEProtocol.honestLoop, handle_prot_poll0 prot κ {1} (by decide)]
    exact congrArg (PMF.bind (prot.finish0 κ st₀).eval) (funext fun k₀ =>
      congrArg (PMF.bind (prot.finish1 κ st₁).eval) (funext fun k₁ => by
        cases k₀ <;> cases k₁ <;> rfl))
  | rem + 1, t, st₀, st₁, s₂, htr => by
    uc_norm [PlainPAKEProtocol.startRound0, show t < prot.rounds κ by omega, ↓reduceIte,
      pakeMatchLoop, PlainPAKEProtocol.honestLoop]
    refine congrArg (PMF.bind (prot.send0 κ t st₀).eval) (funext fun ⟨m₀, st₀'⟩ => ?_)
    have hr0 : ((corruptRouter {1} (prot.toProtocol κ {1})).handle (.inr (.inr .readMsg0))).run
        ((.sending sid t m₀ st₀', s₂) : (corruptRouter {1} (prot.toProtocol κ {1})).State) =
        pure (.inr (.msg0 (some m₀)), (.sending sid t m₀ st₀', s₂)) := rfl
    uc_norm [hr0]
    refine congrArg (PMF.bind (prot.step1 κ t st₁ m₀).eval) (funext fun ⟨m₁, st₁'⟩ => ?_)
    uc_norm [handle_prot_deliverTo0 prot κ {1}]
    refine congrArg (PMF.bind (prot.recv0 κ t st₀' m₁).eval) (funext fun a => ?_)
    have ih := eval_pakeMatchLoop_runFrom prot sid κ rem (t + 1) a st₁' s₂ (by omega)
    uc_norm [] at ih
    exact ih

private theorem eval_honestLoop_runFrom [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (sid : PAKESessionId) (κ : ℕ) :
    ∀ rem t (st₀ : State0) (st₁ : State1) (out : Option Msg),
      t + rem = prot.rounds κ →
      ((prot.startRound0 κ sid t st₀).eval.bind fun p₀ =>
        ((if 0 < rem then pure (PAKEP1State.waiting sid t out st₁)
          else (fun k => PAKEP1State.done sid out k) <$> prot.finish1 κ st₁).eval.bind fun p₁ =>
          (Prod.fst <$> Machine.closeProgram
            ((corruptRouter ∅ (prot.toProtocol κ ∅)).runFrom
              (do
                if ← honestPAKEEnvLoop Msg Key rem then do
                  let out₀ ← queryParty 0 (.poll sid)
                  let out₁ ← queryParty 1 (.poll sid)
                  return match out₀, out₁ with
                    | some (.key a), some (.key b) => decide (a = b) | _, _ => false
                else return false)
              ((p₀, p₁) : (corruptRouter ∅ (prot.toProtocol κ ∅)).State))).eval)) =
      (do
        let (st₀', st₁') ← prot.honestLoop κ rem t st₀ st₁
        let k₀ ← prot.finish0 κ st₀'
        let k₁ ← prot.finish1 κ st₁'
        return match k₀, k₁ with | some a, some b => decide (a = b) | _, _ => false).eval
  | 0, t, st₀, st₁, out, htr => by
    uc_norm [PlainPAKEProtocol.startRound0, show ¬ (t < prot.rounds κ) by omega,
      Nat.lt_irrefl, ↓reduceIte,
      honestPAKEEnvLoop, PlainPAKEProtocol.honestLoop, handle_prot_poll0 prot κ ∅ (by decide),
      handle_prot_poll1 prot κ ∅ (by decide)]
    exact congrArg (PMF.bind (prot.finish0 κ st₀).eval) (funext fun k₀ =>
      congrArg (PMF.bind (prot.finish1 κ st₁).eval) (funext fun k₁ => by
        cases k₀ <;> cases k₁ <;> rfl))
  | rem + 1, t, st₀, st₁, out, htr => by
    uc_norm [PlainPAKEProtocol.startRound0, show t < prot.rounds κ by omega, ↓reduceIte,
      Nat.succ_pos rem, honestPAKEEnvLoop, PlainPAKEProtocol.honestLoop]
    refine congrArg (PMF.bind (prot.send0 κ t st₀).eval) (funext fun ⟨m₀, st₀'⟩ => ?_)
    have hr0 : ((corruptRouter ∅ (prot.toProtocol κ ∅)).handle (.inr (.inr .readMsg0))).run
        ((.sending sid t m₀ st₀', .waiting sid t out st₁) :
          (corruptRouter ∅ (prot.toProtocol κ ∅)).State) =
        pure (.inr (.msg0 (some m₀)), (.sending sid t m₀ st₀', .waiting sid t out st₁)) := rfl
    uc_norm [hr0, handle_prot_deliverTo1 prot κ ∅]
    refine congrArg (PMF.bind _) (funext fun (m₁, st₁') => ?_)
    by_cases hrem : t + 1 < prot.rounds κ
    · have hr1 : ((corruptRouter ∅ (prot.toProtocol κ ∅)).handle (.inr (.inr .readMsg1))).run
          ((.sending sid t m₀ st₀', .waiting sid (t + 1) (some m₁) st₁') :
            (corruptRouter ∅ (prot.toProtocol κ ∅)).State) =
          pure (.inr (.msg1 (some m₁)),
            (.sending sid t m₀ st₀', .waiting sid (t + 1) (some m₁) st₁')) := rfl
      uc_norm [hrem, show 0 < rem by omega, ↓reduceIte, hr1, handle_prot_deliverTo0 prot κ ∅]
      refine congrArg (PMF.bind (prot.recv0 κ t st₀' m₁).eval) (funext fun a => ?_)
      have ih := eval_honestLoop_runFrom prot sid κ rem (t + 1) a st₁' (some m₁) (by omega)
      uc_norm [show 0 < rem by omega, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind] at ih
      exact ih
    · have hrem0 : rem = 0 := by omega
      subst hrem0
      have hr1 : ∀ k₁, ((corruptRouter ∅ (prot.toProtocol κ ∅)).handle (.inr (.inr .readMsg1))).run
          ((.sending sid t m₀ st₀', .done sid (some m₁) k₁) :
            (corruptRouter ∅ (prot.toProtocol κ ∅)).State) =
          pure (.inr (.msg1 (some m₁)), (.sending sid t m₀ st₀', .done sid (some m₁) k₁)) :=
        fun _ => rfl
      uc_norm [hrem, Bool.false_eq_true, ↓reduceIte, hr1, handle_prot_deliverTo0 prot κ ∅,
        PlainPAKEProtocol.startRound0, honestPAKEEnvLoop, handle_prot_poll0 prot κ ∅ (by decide),
        handle_prot_poll1 prot κ ∅ (by decide)]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind (prot.recv0 κ t st₀' m₁).eval) (funext fun st₀'' => ?_)
      simp only [PlainPAKEProtocol.honestLoop, ProbComp.eval_pure, PMF.pure_bind]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind (prot.finish0 κ st₀'').eval) (funext fun k₀ =>
        congrArg (PMF.bind (prot.finish1 κ st₁').eval) (funext fun k₁ => by
          cases k₀ <;> cases k₁ <;> rfl))

/-- Honest execution (`C = empty`, `dummyAdversary`) of `honestPAKEEnv` equals
`prot.acceptGame`. -/
theorem eval_exec_honestPAKEEnv [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) (κ : ℕ) (z : List Bool) :
    (exec prot.toProtocol (dummyAdversary 2 _ _) ∅
      (honestPAKEEnv prot samplePwd sid) κ z).eval = prot.acceptGame samplePwd sid κ := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, honestPAKEEnv,
    PlainPAKEProtocol.acceptGame,
    handle_prot_newSession0 prot κ ∅ (by decide), handle_prot_newSession1 prot κ ∅ (by decide)]
  rw [show (corruptRouter ∅ (prot.toProtocol κ ∅)).init.eval = PMF.pure (.idle, .idle) from rfl]
  refine (PMF.pure_bind _ _).trans ?_
  refine congrArg (PMF.bind (samplePwd κ).eval) (funext fun pw => ?_)
  rw [handle_prot_newSession0 prot κ ∅ (by decide) sid pw .idle]
  uc_norm [handle_prot_newSession1 prot κ ∅ (by decide)]
  refine congrArg (PMF.bind (prot.init0 κ sid pw).eval) (funext fun st₀ => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind (prot.init1 κ sid pw).eval) (funext fun st₁ => ?_)
  have h := eval_honestLoop_runFrom prot sid κ (prot.rounds κ) 0 st₀ st₁ none (Nat.zero_add _)
  uc_norm [] at h
  by_cases h0 : 0 < prot.rounds κ
  · simp only [h0, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind] at h ⊢
    exact (congrArg (PMF.bind _) (funext fun p₀ => rfl)).trans h
  · simp only [h0, ↓reduceIte] at h ⊢
    exact (congrArg (PMF.bind _) (funext fun p₀ => rfl)).trans h

/-- Real execution (`C = {1}`, `dummyAdversary`) of `pakeMatchEnv` equals `prot.acceptGame`. -/
theorem eval_exec_real_pakeMatchEnv [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) (κ : ℕ) (z : List Bool) :
    (exec prot.toProtocol (dummyAdversary 2 _ _) {1}
      (pakeMatchEnv prot samplePwd sid) κ z).eval = prot.acceptGame samplePwd sid κ := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, pakeMatchEnv,
    PlainPAKEProtocol.acceptGame]
  rw [show (corruptRouter {1} (prot.toProtocol κ {1})).init.eval = PMF.pure (.idle, .idle) from rfl]
  refine (PMF.pure_bind _ _).trans ?_
  refine congrArg (PMF.bind (samplePwd κ).eval) (funext fun pw => ?_)
  rw [handle_prot_newSession0 prot κ {1} (by decide) sid pw .idle]
  uc_norm []
  refine congrArg (PMF.bind (prot.init0 κ sid pw).eval) (funext fun st₀ => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun st₁ => ?_)
  have h := eval_pakeMatchLoop_runFrom prot sid κ (prot.rounds κ) 0 st₀ st₁ .idle (Nat.zero_add _)
  uc_norm [] at h
  refine h.trans ?_
  exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun k₀ =>
    congrArg (PMF.bind _) (funext fun k₁ => by cases k₀ <;> cases k₁ <;> simp)))

end RealExec

/-! ### 4. Ideal `C = {1}` upper bound via `pakeExtractEnv` -/

section IdealMatchBound
variable {State0 State1 Msg Key : Type}

private def pakeMatchTail [DecidableEq Key] (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (sid : PAKESessionId) (κ : ℕ) (rem t : ℕ) (st₁ : State1) :
    ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))) Bool := do
  match ← pakeMatchLoop prot κ rem t st₁ with
  | some st₁' =>
    let out₀ ← queryParty 0 (.poll sid)
    let k₁? ← ProbOracleComp.sample (prot.finish1 κ st₁')
    return match k₁?, out₀ with | some k₁, some (.key k₀) => decide (k₀ = k₁) | _, _ => false
  | none => return false

private noncomputable def matchNoGuessTail (sid : PAKESessionId) (pw : List Bool)
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) :
    ℕ → ℕ → State1 → (S₁ κ {1}).State → (PAKEStatus × Bool × Bool) → PMF Bool
  | 0, _, _, _, (_, _, hit) => PMF.pure hit
  | rem + 1, t, st₁, stS, x =>
    (ProbOracleComp.runWith (fun q y => PMF.pure (noGuess1Step sid pw q y))
      (((S₁ κ {1}).handle (.inr .readMsg0)).run stS) x).bind fun ((r₀, stS'), x') =>
      match r₀ with
      | .inr (.msg0 (some m₀)) =>
        (prot.step1 κ t st₁ m₀).eval.bind fun (m₁, st₁') =>
          (ProbOracleComp.runWith (fun q y => PMF.pure (noGuess1Step sid pw q y))
            (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') x').bind fun ((_, stS''), x'') =>
            matchNoGuessTail sid pw prot S₁ κ rem (t + 1) st₁' stS'' x''
      | _ => PMF.pure x'.2.2

private theorem matchNoGuessTail_hit (sid : PAKESessionId) (pw : List Bool)
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) :
    ∀ rem t st₁ stS s c,
      matchNoGuessTail sid pw prot S₁ κ rem t st₁ stS (s, c, true) = PMF.pure true
  | 0, _, _, _, _, _ => rfl
  | rem + 1, t, st₁, stS, s, c => by
    dsimp only [matchNoGuessTail]
    refine noGuess1_bind_hit sid pw _ s c
      (fun (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State) y =>
        match x.1 with
        | .inr (.msg0 (some m₀)) =>
          (prot.step1 κ t st₁ m₀).eval.bind fun (m₁, st₁') =>
            (ProbOracleComp.runWith (fun q y => PMF.pure (noGuess1Step sid pw q y))
              (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run x.2) y).bind fun ((_, stS''), x'') =>
              matchNoGuessTail sid pw prot S₁ κ rem (t + 1) st₁' stS'' x''
        | _ => PMF.pure y.2.2)
      fun ⟨r₀, stS'⟩ s' c' => ?_
    rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try rfl
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun (m₁, st₁') _ => ?_).trans
      (PMF.bind_const _ _)
    exact noGuess1_bind_hit sid pw _ s' c'
      (fun (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State) y =>
        matchNoGuessTail sid pw prot S₁ κ rem (t + 1) st₁' x.2 y)
      fun ⟨_, stS''⟩ s'' c'' =>
        matchNoGuessTail_hit sid pw prot S₁ κ rem (t + 1) st₁' stS'' s'' c''

private theorem matchNoGuessTail_int (sid : PAKESessionId) (pw : List Bool)
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) :
    ∀ rem t st₁ stS c,
      matchNoGuessTail sid pw prot S₁ κ rem t st₁ stS (.interrupted, c, false) = PMF.pure false
  | 0, _, _, _, _ => rfl
  | rem + 1, t, st₁, stS, c => by
    dsimp only [matchNoGuessTail]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun ((r₀, stS'), s', c', h') hx => ?_).trans (PMF.bind_const _ _)
    rcases (noGuess1_status_mono sid pw _ .interrupted c false
      ((r₀, stS'), s', c', h') hx).2 rfl with ⟨hs, hh⟩
    subst hs; subst hh
    rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try rfl
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun (m₁, st₁') _ => ?_).trans
      (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun ((_, stS''), s'', c'', h'') hx' => ?_).trans (PMF.bind_const _ _)
    rcases (noGuess1_status_mono sid pw _ .interrupted c' false
      ((_, stS''), s'', c'', h'') hx').2 rfl with ⟨hs', hh'⟩
    subst hs'; subst hh'
    exact matchNoGuessTail_int sid pw prot S₁ κ rem (t + 1) st₁' stS'' c''

private theorem pakeMatchTail_step [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key) (κ : ℕ)
    (rem t : ℕ) (st₁ : State1) (stS : (S₁ κ {1}).State) (sF : PAKEState Key) :
    (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
      (pakeMatchTail prot sid κ (rem + 1) t st₁) (stS, sF))).map Prod.fst =
    (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
      (((S₁ κ {1}).handle (.inr .readMsg0)).run stS) sF).bind fun ((r₀, stS'), sF') =>
      match r₀ with
      | .inr (.msg0 (some m₀)) =>
        (prot.step1 κ t st₁ m₀).eval.bind fun (m₁, st₁') =>
          (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
            (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') sF').bind
            fun ((_, stS''), sF'') =>
            (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
              (pakeMatchTail prot sid κ rem (t + 1) st₁') (stS'', sF''))).map Prod.fst
      | _ => PMF.pure false := by
  refine (execMachine_fpake_runFrom_map sampleKey S₁ κ {1}
    (pakeMatchTail prot sid κ (rem + 1) t st₁) stS sF Prod.fst).trans ?_
  let M := liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})
  let sA : M.State := stS
  have heq : pakeMatchTail prot sid κ (rem + 1) t st₁ =
      (queryAdv (.inr .readMsg0) >>= fun
        | .inr (.msg0 (some m₀)) =>
          ProbOracleComp.sample (prot.step1 κ t st₁ m₀) >>= fun y =>
            queryAdv (.inr (.deliverTo0 y.1)) >>= fun _ =>
              pakeMatchTail prot sid κ rem (t + 1) y.2
        | _ => pure false) := by
    simp only [pakeMatchTail, pakeMatchLoop, bind_assoc]
    refine congrArg (queryAdv _ >>= ·) (funext fun r₀ => ?_)
    rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> simp only [pure_bind, bind_assoc]
  rw [heq]
  change PMF.map (fun x => x.1.1) (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1})
    (M.runFrom (queryAdv (.inr .readMsg0) >>= _) sA) sF) = _
  rw [Machine.runFrom_bind M, Machine.runFrom_query M,
    liftAdversary_handle_inr]
  have hrb := ProbOracleComp.runWith_bind (fpakeRouterStep sampleKey {1})
    (Machine.liftRightProgram (partySpec 2 PAKEInput (PAKEOutput Key))
      (((S₁ κ {1}).handle (.inr .readMsg0)).run stS))
    (fun x => M.runFrom
      (match x.1 with
        | .inr (.msg0 (some m₀)) =>
          ProbOracleComp.sample (prot.step1 κ t st₁ m₀) >>= fun y =>
            queryAdv (.inr (.deliverTo0 y.1)) >>= fun _ =>
              pakeMatchTail prot sid κ rem (t + 1) y.2
        | _ => pure false) x.2) sF
  refine (congrArg (PMF.map fun x => x.1.1) hrb).trans ?_
  rw [runWith_fpake_inr, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨r₀, stS'⟩, sF'⟩ => ?_)
  rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩
  · dsimp only; let sA' : M.State := stS'
    change PMF.map (fun x => x.1.1)
      (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1}) (M.runFrom (pure false) sA') sF') = _
    rw [Machine.runFrom_pure M, ProbOracleComp.runWith_pure, PMF.pure_map]
  · dsimp only; let sA' : M.State := stS'
    change PMF.map (fun x => x.1.1)
      (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1}) (M.runFrom (pure false) sA') sF') = _
    rw [Machine.runFrom_pure M, ProbOracleComp.runWith_pure, PMF.pure_map]
  · dsimp only
    let sA' : M.State := stS'
    change PMF.map (fun x => x.1.1)
      (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1})
        (M.runFrom (ProbOracleComp.sample (prot.step1 κ t st₁ m₀) >>= fun y =>
          queryAdv (.inr (.deliverTo0 y.1)) >>= fun _ =>
            pakeMatchTail prot sid κ rem (t + 1) y.2) sA') sF') = _
    rw [Machine.runFrom_bind M, Machine.runFrom_sample M, ProbOracleComp.runWith_bind]
    simp only [map_eq_bind_pure_comp, Function.comp_def,
      ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, PMF.pure_bind,
      PMF.map_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨m₁, st₁'⟩ => ?_)
    rw [Machine.runFrom_bind M, Machine.runFrom_query M, liftAdversary_handle_inr]
    have hrb2 := ProbOracleComp.runWith_bind (fpakeRouterStep sampleKey {1})
      (Machine.liftRightProgram (partySpec 2 PAKEInput (PAKEOutput Key))
        (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS'))
      (fun x => M.runFrom (pakeMatchTail prot sid κ rem (t + 1) st₁') x.2) sF'
    refine (congrArg (PMF.map fun x => x.1.1) hrb2).trans ?_
    rw [runWith_fpake_inr, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨_, stS''⟩, sF''⟩ => ?_)
    exact (execMachine_fpake_runFrom_map sampleKey S₁ κ {1}
      (pakeMatchTail prot sid κ rem (t + 1) st₁') stS'' sF'' Prod.fst).symm
  · dsimp only; let sA' : M.State := stS'
    change PMF.map (fun x => x.1.1)
      (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1}) (M.runFrom (pure false) sA') sF') = _
    rw [Machine.runFrom_pure M, ProbOracleComp.runWith_pure, PMF.pure_map]
  · dsimp only; let sA' : M.State := stS'
    change PMF.map (fun x => x.1.1)
      (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1}) (M.runFrom (pure false) sA') sF') = _
    rw [Machine.runFrom_pure M, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem pakeMatchTail_zero_le [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (pw : List Bool) (S₁ : PlainPAKESim Msg Key) (κ : ℕ)
    {εKey : ℝ≥0} (hKey : ∀ k, (sampleKey κ).eval k ≤ εKey)
    (t : ℕ) (st₁ : State1) (stS : (S₁ κ {1}).State) (s0 : PAKEStatus) (c0 : Bool) :
    ((hydrate0 sampleKey κ sid pw (s0, c0)).bind fun sF =>
      (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
        (pakeMatchTail prot sid κ 0 t st₁) (stS, sF))).map Prod.fst) true ≤ εKey := by
  have hpoll : ∀ sF : PAKEState Key,
      (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
        (pakeMatchTail prot sid κ 0 t st₁) (stS, sF))).map Prod.fst =
      (prot.finish1 κ st₁).eval.bind fun k₁? =>
        PMF.pure (match k₁?, (fpakeOnInput 0 (.poll sid) sF).1 with
          | some k₁, some (.key k₀) => decide (k₀ = k₁) | _, _ => false) := fun sF => by
    refine (execMachine_fpake_runFrom_map sampleKey S₁ κ {1}
      (pakeMatchTail prot sid κ 0 t st₁) stS sF Prod.fst).trans ?_
    let sA : (liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key)
        (S₁ κ {1})).State := stS
    change PMF.map (fun x => x.1.1) (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1})
      ((liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})).runFrom
        (do
          let out₀ ← queryParty 0 (.poll sid)
          let k₁? ← ProbOracleComp.sample (prot.finish1 κ st₁)
          return match k₁?, out₀ with
            | some k₁, some (.key k₀) => decide (k₀ = k₁) | _, _ => false) sA) sF) = _
    rw [Machine.runFrom_bind (liftAdversary (S₁ κ {1})), Machine.runFrom_query,
      liftAdversary_handle_inl, map_eq_bind_pure_comp]
    let qP : ProbOracleComp
        (protocolSpec 2 PAKEInput (PAKEOutput Key) (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
          (RoutedNetR (PAKEOutput Key) PAKEBackR)) (Option (PAKEOutput Key)) :=
      ProbOracleComp.query (Sum.inl (0, PAKEInput.poll sid))
    have hba : (do
        let x ← qP >>= pure ∘ fun a => (a, stS)
        (liftAdversary (S₁ κ {1})).runFrom
          (do
            let k₁? ← ProbOracleComp.sample (prot.finish1 κ st₁)
            pure (match k₁?, x.1 with
              | some k₁, some (PAKEOutput.key k₀) => decide (k₀ = k₁) | _, _ => false)) x.2) =
      qP >>= fun r =>
        (liftAdversary (S₁ κ {1})).runFrom
          (do
            let k₁? ← ProbOracleComp.sample (prot.finish1 κ st₁)
            pure (match k₁?, r with
              | some k₁, some (PAKEOutput.key k₀) => decide (k₀ = k₁) | _, _ => false)) stS :=
      by simp only [bind_assoc, pure_bind, Function.comp_def]
    refine (congrArg (fun p => PMF.map (fun x => x.1.1)
      (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1}) p sF)) hba).trans ?_
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      show fpakeRouterStep sampleKey {1} (.inl (0, .poll sid)) sF =
          PMF.pure ((fpakeOnInput 0 (.poll sid) sF).1, sF) from by
        simp only [fpakeRouterStep, fpakeOnInput, PAKEState.isCorrupt]
        cases sF.corrupt0 <;> cases sF.getRecord 0 sid <;> rfl]
    rw [PMF.pure_bind]
    let M := liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})
    let sA0 : M.State := stS
    change PMF.map (fun x => x.1.1)
      (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1})
        (M.runFrom (ProbOracleComp.sample (prot.finish1 κ st₁) >>= fun k₁? =>
          pure (match k₁?, (fpakeOnInput 0 (.poll sid) sF).1 with
            | some k₁, some (.key k₀) => decide (k₀ = k₁) | _, _ => false)) sA0) sF) = _
    rw [Machine.runFrom_bind M, Machine.runFrom_sample M, ProbOracleComp.runWith_bind]
    simp only [map_eq_bind_pure_comp, Function.comp_def,
      ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, PMF.pure_bind,
      PMF.map_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun k₁? => ?_)
    rw [Machine.runFrom_pure M, ProbOracleComp.runWith_pure, PMF.pure_map]
  simp_rw [hpoll, hydrate0, PMF.bind_map]
  cases c0 with
  | false => simp [hydrateKey0, fpakeOnInput, mkState0, PAKEState.isCorrupt, PAKEState.getRecord,
      PMF.bind_const]
  | true =>
    simp only [hydrateKey0, ↓reduceIte, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm, PMF.bind_apply]
    calc ∑' k₁?, (prot.finish1 κ st₁).eval k₁? * _
        ≤ ∑' k₁?, (prot.finish1 κ st₁).eval k₁? * εKey := tsum_le_tsum fun k₁? =>
          mul_le_mul_right (by cases k₁? with
            | none => simp
            | some k₁ => simpa [fpakeOnInput, mkState0, PAKEState.isCorrupt, PAKEState.getRecord,
                PMF.bind_apply, eq_comm] using hKey k₁) _
      _ = εKey := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem supp_fpakeNetStep_mkState0 (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (pw : List Bool) (s0 : PAKEStatus) (k? : Option Key)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    {x : RoutedNetR (PAKEOutput Key) PAKEBackR × PAKEState Key}
    (hx : x ∈ (fpakeNetStep sampleKey {1} q (mkState0 κ sid pw s0 k?)).support) :
    ∃ s' k'?, x.2 = mkState0 κ sid pw s' k'? := by
  have ne0 : ∀ {sid' : PAKESessionId} {p : Fin 2}, ¬ (p = 0 ∧ sid' = sid) →
      ({ party := p, sid := sid' } : PAKESessionKey) ≠ { party := 0, sid := sid } := by
    intro sid' p h heq; injection heq with hp hs; exact h ⟨hp, hs⟩
  rcases q with ⟨i, inp⟩ | bq
  · fin_cases i
    · simp only [fpakeNetStep, fpakeRouterStep, mkState0,
        Fin.isValue, Fin.zero_eta, Finset.mem_singleton, Fin.reduceEq, ↓reduceIte,
        PMF.mem_support_pure_iff] at hx
      subst hx; exact ⟨s0, k?, rfl⟩
    · simp only [fpakeNetStep, fpakeRouterStep, fpakeOnInput, mkState0, PAKEState.isCorrupt,
        Fin.isValue, Fin.mk_one, Finset.mem_singleton, ↓reduceIte,
        PMF.mem_support_pure_iff] at hx
      subst hx; exact ⟨s0, k?, rfl⟩
  · cases bq with
    | listSessions =>
      simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0,
        PMF.mem_support_map_iff, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        exists_eq_left] at hx
      subst hx; exact ⟨s0, k?, rfl⟩
    | readSession sid' p =>
      by_cases h : p = 0 ∧ sid' = sid
      · rcases h with ⟨rfl, rfl⟩
        simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0, PAKEState.getView,
          PAKEState.getRecord, List.lookup, beq_self_eq_true, PMF.mem_support_map_iff,
          ProbComp.eval_pure, PMF.mem_support_pure_iff, exists_eq_left] at hx
        subst hx; exact ⟨s0, k?, rfl⟩
      · simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0, PAKEState.getView,
          PAKEState.getRecord, List.lookup, beq_false_of_ne (ne0 h), PMF.mem_support_map_iff,
          ProbComp.eval_pure, PMF.mem_support_pure_iff, exists_eq_left] at hx
        subst hx; exact ⟨s0, k?, rfl⟩
    | testPwd sid' p g =>
      by_cases h : p = 0 ∧ sid' = sid
      · rcases h with ⟨rfl, rfl⟩
        by_cases hc : s0 = .fresh ∧ k? = none
        · rcases hc with ⟨rfl, rfl⟩
          by_cases hg : g = pw
          · subst hg
            simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0,
              PAKEState.getRecord, List.lookup, beq_self_eq_true, PAKEState.setRecord,
              Cslib.ForMathlib.List.upsertAssoc, ↓reduceIte,
              PMF.mem_support_map_iff, ProbComp.eval_pure, PMF.mem_support_pure_iff,
              exists_eq_left] at hx
            subst hx; exact ⟨.compromised, none, rfl⟩
          · simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0,
              PAKEState.getRecord, List.lookup, beq_self_eq_true, PAKEState.setRecord,
              Cslib.ForMathlib.List.upsertAssoc, beq_iff_eq, hg, ↓reduceIte,
              PMF.mem_support_map_iff, ProbComp.eval_pure, PMF.mem_support_pure_iff,
              exists_eq_left] at hx
            subst hx; exact ⟨.interrupted, none, rfl⟩
        · have hf : (s0 == .fresh && k?.isNone) = false := by cases s0 <;> cases k? <;> simp_all
          simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0, PAKEState.getRecord,
            List.lookup, beq_self_eq_true, hf, Bool.false_eq_true, ↓reduceIte,
            PMF.mem_support_map_iff, ProbComp.eval_pure, PMF.mem_support_pure_iff,
            exists_eq_left] at hx
          subst hx; exact ⟨s0, k?, rfl⟩
      · simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0, PAKEState.getRecord,
          List.lookup, beq_false_of_ne (ne0 h), PMF.mem_support_map_iff, ProbComp.eval_pure,
          PMF.mem_support_pure_iff, exists_eq_left] at hx
        subst hx; exact ⟨s0, k?, rfl⟩
    | newKey sid' p chosen? =>
      by_cases h : p = 0 ∧ sid' = sid
      · rcases h with ⟨rfl, rfl⟩
        cases k? with
        | some k =>
          simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0, PAKEState.getRecord,
            List.lookup, beq_self_eq_true, Option.isSome_some, ↓reduceIte,
            PMF.mem_support_map_iff, ProbComp.eval_pure, PMF.mem_support_pure_iff,
            exists_eq_left] at hx
          subst hx; exact ⟨s0, some k, rfl⟩
        | none =>
          cases s0 with
          | compromised =>
            cases chosen? with
            | none =>
              simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0,
                PAKEState.getRecord, List.lookup, beq_self_eq_true, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte, PAKEState.setRecord,
                Cslib.ForMathlib.List.upsertAssoc,
                PMF.mem_support_map_iff, ProbComp.eval_bind, ProbComp.eval_pure,
                PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
              rcases hx with ⟨_, ⟨k, _, rfl⟩, rfl⟩; exact ⟨.compromised, some k, rfl⟩
            | some k =>
              simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0,
                PAKEState.getRecord, List.lookup, beq_self_eq_true, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte, PAKEState.setRecord,
                Cslib.ForMathlib.List.upsertAssoc,
                PMF.mem_support_map_iff, ProbComp.eval_pure, PMF.mem_support_pure_iff,
                exists_eq_left] at hx
              subst hx; exact ⟨.compromised, some k, rfl⟩
          | fresh | interrupted =>
            simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0,
              PAKEState.getRecord, List.lookup, beq_self_eq_true, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, PAKEState.setRecord,
              Cslib.ForMathlib.List.upsertAssoc, PAKEState.freshPartnerKey, PAKEState.isCorrupt,
              Fin.isValue, show partner (0 : Fin 2) = 1 from rfl, Fin.reduceEq,
              PMF.mem_support_map_iff, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
            rcases hx with ⟨_, ⟨k, _, rfl⟩, rfl⟩; exact ⟨_, some k, rfl⟩
      · simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0, PAKEState.getRecord,
          List.lookup, beq_false_of_ne (ne0 h), PMF.mem_support_map_iff, ProbComp.eval_pure,
          PMF.mem_support_pure_iff, exists_eq_left] at hx
        subst hx; exact ⟨s0, k?, rfl⟩

private theorem supp_runWith_fpakeNetStep_mkState0 {α : Type} (sampleKey : ℕ → ProbComp Key)
    (κ : ℕ) (sid : PAKESessionId) (pw : List Bool)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) :
    ∀ s0 k? {x : α × PAKEState Key},
      x ∈ (ProbOracleComp.runWith (fpakeNetStep sampleKey {1}) prog
        (mkState0 κ sid pw s0 k?)).support →
      ∃ s' k'?, x.2 = mkState0 κ sid pw s' k'? := by
  induction prog using ProbOracleComp.induction with
  | pure _ =>
    intro s0 k? _ hx
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
    exact ⟨s0, k?, by rw [hx]⟩
  | sample_bind _ _ ih =>
    intro s0 k? _ hx
    simp only [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hx
    rcases hx with ⟨r, _, hr⟩; exact ih r s0 k? hr
  | query_bind q _ ih =>
    intro s0 k? _ hx
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      PMF.mem_support_bind_iff] at hx
    rcases hx with ⟨⟨r, s1⟩, hs1, hr⟩
    rcases supp_fpakeNetStep_mkState0 sampleKey κ sid pw s0 k? q hs1 with ⟨s1', k1'?, rfl⟩
    exact ih r s1' k1'? hr

private theorem pakeMatchTail_fpake_le_noGuess [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (pw : List Bool) (S₁ : PlainPAKESim Msg Key) (κ : ℕ)
    {εKey : ℝ≥0} (hKey : ∀ k, (sampleKey κ).eval k ≤ εKey) :
    ∀ rem t st₁ stS s0 c0, s0 ≠ .compromised →
      ((hydrate0 sampleKey κ sid pw (s0, c0)).bind fun sF =>
        (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
          (pakeMatchTail prot sid κ rem t st₁) (stS, sF))).map Prod.fst) true ≤
      matchNoGuessTail sid pw prot S₁ κ rem t st₁ stS (s0, c0, false) true + εKey
  | 0, t, st₁, stS, s0, c0, _ => by
    simpa [matchNoGuessTail] using pakeMatchTail_zero_le prot sampleKey sid pw S₁ κ hKey t st₁ stS
      s0 c0
  | rem + 1, t, st₁, stS, s0, c0, hs0 => by
    have hstep := fun sF => pakeMatchTail_step prot sampleKey sid S₁ κ rem t st₁ stS sF
    simp_rw [hstep]; dsimp only [matchNoGuessTail]
    have hlhs : ((hydrate0 sampleKey κ sid pw (s0, c0)).bind fun sF =>
        (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
          (((S₁ κ {1}).handle (.inr .readMsg0)).run stS) sF).bind fun ((r₀, stS'), sF') =>
          match r₀ with
          | .inr (.msg0 (some m₀)) => (prot.step1 κ t st₁ m₀).eval.bind fun (m₁, st₁') =>
              (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
                (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') sF').bind
                fun ((_, stS''), sF'') =>
                (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
                  (pakeMatchTail prot sid κ rem (t + 1) st₁') (stS'', sF''))).map Prod.fst
          | _ => PMF.pure false) =
      ((hydrate0 sampleKey κ sid pw (s0, c0)).bind fun sF =>
        (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
          (((S₁ κ {1}).handle (.inr .readMsg0)).run stS) sF).bind fun ((r₀, stS'), sF') =>
          match sF'.getRecord 0 sid with
          | some rec =>
            match r₀ with
            | .inr (.msg0 (some m₀)) => (prot.step1 κ t st₁ m₀).eval.bind fun (m₁, st₁') =>
                (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
                  (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS')
                  (mkState0 κ sid pw rec.status rec.key)).bind fun ((_, stS''), sF'') =>
                  (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
                    (pakeMatchTail prot sid κ rem (t + 1) st₁') (stS'', sF''))).map Prod.fst
            | _ => PMF.pure false
          | none => PMF.pure false) := by
      refine PMF.bind_congr_on_support _ _ _ fun sF hsF => ?_
      simp only [hydrate0, PMF.mem_support_map_iff] at hsF
      rcases hsF with ⟨k?, _, rfl⟩
      refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨r₀, stS'⟩, sF'⟩ hx => ?_
      rcases supp_runWith_fpakeNetStep_mkState0 sampleKey κ sid pw _ s0 k? hx with ⟨s', k'?, rfl⟩
      simp [mkState0, PAKEState.getRecord]
    rw [hlhs]
    refine fpake_vs_noGuess1_prog sampleKey κ sid pw _ (s0, c0) hs0
      (fun (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State) (s', _) k? =>
        match x.1 with
        | .inr (.msg0 (some m₀)) => (prot.step1 κ t st₁ m₀).eval.bind fun (m₁, st₁') =>
            (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
              (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run x.2)
              (mkState0 κ sid pw s' k?)).bind fun ((_, stS''), sF'') =>
              (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
                (pakeMatchTail prot sid κ rem (t + 1) st₁') (stS'', sF''))).map Prod.fst
        | _ => PMF.pure false)
      (fun (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State) x' =>
        match x.1 with
        | .inr (.msg0 (some m₀)) => (prot.step1 κ t st₁ m₀).eval.bind fun (m₁, st₁') =>
            (ProbOracleComp.runWith (fun q y => PMF.pure (noGuess1Step sid pw q y))
              (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run x.2) x').bind
                fun ((_, stS''), x'') =>
              matchNoGuessTail sid pw prot S₁ κ rem (t + 1) st₁' stS'' x''
        | _ => PMF.pure x'.2.2)
      (fun ⟨r₀, stS'⟩ s' c' hs' => by
        rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩
        · simp [PMF.bind_const]
        · simp [PMF.bind_const]
        · dsimp only
          rw [PMF.bind_comm (hydrateKey0 sampleKey κ c') (prot.step1 κ t st₁ m₀).eval,
            PMF.bind_apply, PMF.bind_apply,
            show (εKey : ℝ≥0∞) = ∑' p, (prot.step1 κ t st₁ m₀).eval p * εKey by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul], ← tsum_add]
          refine tsum_le_tsum fun ⟨m₁, st₁'⟩ => ?_
          rw [← mul_add]
          refine mul_le_mul_right ?_ _
          have hsub := fpake_vs_noGuess1_prog sampleKey κ sid pw
            (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') (s', c') hs'
            (fun (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State)
                (s'', _) k? =>
              (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
                (pakeMatchTail prot sid κ rem (t + 1) st₁')
                (x.2, mkState0 κ sid pw s'' k?))).map Prod.fst)
            (fun (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State) x'' =>
              matchNoGuessTail sid pw prot S₁ κ rem (t + 1) st₁' x.2 x'')
            (fun ⟨_, stS''⟩ s'' c'' hs'' => by
              simpa only [hydrate0, PMF.bind_map, Function.comp_def] using
                pakeMatchTail_fpake_le_noGuess prot sampleKey sid pw S₁ κ hKey rem (t + 1)
                  st₁' stS'' s'' c'' hs'')
            (fun ⟨_, stS''⟩ s'' c'' =>
              matchNoGuessTail_hit sid pw prot S₁ κ rem (t + 1) st₁' stS'' s'' c'')
          have hl2 : ((hydrate0 sampleKey κ sid pw (s', c')).bind fun sF' =>
              (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
                (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') sF').bind
                fun x =>
                (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
                  (pakeMatchTail prot sid κ rem (t + 1) st₁') (x.1.2, x.2))).map Prod.fst) true =
            ((hydrate0 sampleKey κ sid pw (s', c')).bind fun sF' =>
              (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
                (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') sF').bind
                fun x =>
                match x.2.getRecord 0 sid with
                | some rec =>
                  (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
                    (pakeMatchTail prot sid κ rem (t + 1) st₁')
                    (x.1.2, mkState0 κ sid pw rec.status rec.key))).map Prod.fst
                | none => PMF.pure false) true := by
            refine congrArg (· true) (PMF.bind_congr_on_support _ _ _ fun sF' hsF' => ?_)
            simp only [hydrate0, PMF.mem_support_map_iff] at hsF'
            rcases hsF' with ⟨k?, _, rfl⟩
            refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨_, stS''⟩, sF''⟩ hx => ?_
            rcases supp_runWith_fpakeNetStep_mkState0 sampleKey κ sid pw _ s' k? hx with
              ⟨s'', k''?, rfl⟩
            simp [mkState0, PAKEState.getRecord]
          dsimp only at hsub
          have hstep_le := (le_of_eq hl2).trans hsub
          simp only [hydrate0, PMF.bind_map, Function.comp_def] at hstep_le
          exact hstep_le
        · simp [PMF.bind_const]
        · simp [PMF.bind_const])
      (fun ⟨r₀, stS'⟩ s' c' => by
        rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try rfl
        refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ⟨m₁, st₁'⟩ _ => ?_).trans
          (PMF.bind_const _ _)
        exact noGuess1_bind_hit sid pw _ s' c'
          (fun (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State) y =>
            matchNoGuessTail sid pw prot S₁ κ rem (t + 1) st₁' x.2 y)
          fun ⟨_, stS''⟩ s'' c'' =>
            matchNoGuessTail_hit sid pw prot S₁ κ rem (t + 1) st₁' stS'' s'' c'')

private theorem matchNoGuessTail_eq_extractLoop
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (sid : PAKESessionId) (pw : List Bool) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) :
    ∀ rem t (st₁ : State1) (stS : (S₁ κ {1}).State) (comp : Bool) (out : Option Msg)
      (s₁ : PAKEP0State State0 Msg Key), t + rem = prot.rounds κ →
      matchNoGuessTail sid pw prot S₁ κ rem t st₁ stS (.fresh, comp, false) =
      ((if 0 < rem then pure (PAKEP1State.waiting sid t out st₁)
        else (fun k => PAKEP1State.done sid out k) <$> prot.finish1 κ st₁).eval.bind fun p₁ =>
        (Prod.fst <$> Machine.closeProgram
          ((corruptRouter {0} (prot.toProtocol κ {0})).runFrom
            (do return decide ((← pakeExtractLoop sid S₁ κ rem stS comp) = some pw))
            ((s₁, p₁) : (corruptRouter {0} (prot.toProtocol κ {0})).State))).eval)
  | 0, _, _, _, _, out, s₁, _ => by
    have hne : (none : Option (List Bool)) ≠ some pw := by simp
    simp only [matchNoGuessTail, pakeExtractLoop, Nat.lt_irrefl, ↓reduceIte, pure_bind,
      decide_eq_false hne, Machine.closeProgram, ProbComp.eval_map]
    exact ((congrArg (PMF.bind _) (funext fun p₁ => by
      let R := corruptRouter {0} (prot.toProtocol κ {0})
      let st0 : R.State := (s₁, p₁)
      have hrf : R.runFrom (pure false) st0 = pure (false, st0) := Machine.runFrom_pure R false st0
      rw [show (corruptRouter {0} (prot.toProtocol κ {0})).runFrom (pure false) (s₁, p₁) =
        pure (false, (s₁, p₁)) from hrf]
      change PMF.map Prod.fst (ProbComp.eval (pure (false, s₁, p₁))) = PMF.pure false
      rw [ProbComp.eval_pure, PMF.pure_map])).trans (PMF.bind_const _ _)).symm
  | rem + 1, t, st₁, stS, comp, out, s₁, htr => by
    dsimp only [matchNoGuessTail]
    refine (show (ProbOracleComp.runWith (fun q y => PMF.pure (noGuess1Step sid pw q y))
          (((S₁ κ {1}).handle (.inr .readMsg0)).run stS) (.fresh, comp, false)).bind
        (fun ((r₀, stS'), x') =>
          match r₀ with
          | .inr (.msg0 (some m₀)) =>
            (prot.step1 κ t st₁ m₀).eval.bind fun (m₁, st₁') =>
              (ProbOracleComp.runWith (fun q y => PMF.pure (noGuess1Step sid pw q y))
                (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') x').bind
                  fun ((_, stS''), x'') =>
                matchNoGuessTail sid pw prot S₁ κ rem (t + 1) st₁' stS'' x''
          | _ => PMF.pure x'.2.2) = _ from ?_)
    refine (noGuess1_hit_eq_runUntilTestPwd sid pw
      (((S₁ κ {1}).handle (.inr .readMsg0)).run stS) comp
      (fun (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State) y =>
        match x.1 with
        | .inr (.msg0 (some m₀)) =>
          (prot.step1 κ t st₁ m₀).eval.bind fun (m₁, st₁') =>
            (ProbOracleComp.runWith (fun q y => PMF.pure (noGuess1Step sid pw q y))
              (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run x.2) y).bind fun ((_, stS''), x'') =>
              matchNoGuessTail sid pw prot S₁ κ rem (t + 1) st₁' stS'' x''
        | _ => PMF.pure y.2.2)
      (fun ⟨r₀, stS'⟩ s' c' => by
        rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try rfl
        refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ⟨m₁, st₁'⟩ _ => ?_).trans
          (PMF.bind_const _ _)
        exact noGuess1_bind_hit sid pw _ s' c'
          (fun (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State) y =>
            matchNoGuessTail sid pw prot S₁ κ rem (t + 1) st₁' x.2 y)
          fun ⟨_, stS''⟩ s'' c'' =>
            matchNoGuessTail_hit sid pw prot S₁ κ rem (t + 1) st₁' stS'' s'' c'')
      (fun ⟨r₀, stS'⟩ c' => by
        rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try rfl
        refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
          fun ⟨m₁, st₁'⟩ _ => ?_).trans (PMF.bind_const _ _)
        refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
          fun ⟨⟨_, stS''⟩, s'', c'', h''⟩ hx => ?_).trans (PMF.bind_const _ _)
        rcases (noGuess1_status_mono sid pw _ .interrupted c' false _ hx).2 rfl with ⟨hs, hh⟩
        subst hs; subst hh
        exact matchNoGuessTail_int sid pw prot S₁ κ rem (t + 1) st₁' stS'' c'')).trans ?_
    uc_norm [Nat.succ_pos rem, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, pakeExtractLoop]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    rcases x with g | ⟨⟨r₀, stS'⟩, comp'⟩
    · let R := corruptRouter {0} (prot.toProtocol κ {0})
      let st0 : R.State := (s₁, PAKEP1State.waiting sid t out st₁)
      have hrf : R.runFrom (pure (some g)) st0 = pure (some g, st0) :=
        Machine.runFrom_pure R (some g) st0
      rw [show (corruptRouter {0} (prot.toProtocol κ {0})).runFrom (pure (some g))
        (s₁, PAKEP1State.waiting sid t out st₁) = pure (some g, st0) from hrf]
      change PMF.pure (decide (g = pw)) = (ProbComp.eval (pure (some g, st0))).bind _
      rw [ProbComp.eval_pure, PMF.pure_bind]
      simp
    · have hnone : PMF.pure false =
          (Machine.closeProgram ((corruptRouter {0} (prot.toProtocol κ {0})).runFrom
            (pure (none : Option (List Bool)))
            (s₁, PAKEP1State.waiting sid t out st₁))).eval.bind
              (fun a => PMF.pure (decide (a.1 = some pw))) := by
        let R := corruptRouter {0} (prot.toProtocol κ {0})
        let st0 : R.State := (s₁, PAKEP1State.waiting sid t out st₁)
        have hrf : R.runFrom (pure (none : Option (List Bool))) st0 = pure (none, st0) :=
          Machine.runFrom_pure R none st0
        rw [show (corruptRouter {0} (prot.toProtocol κ {0})).runFrom
          (pure (none : Option (List Bool))) (s₁, PAKEP1State.waiting sid t out st₁) =
          pure (none, st0) from hrf]
        change PMF.pure false = (ProbComp.eval (pure (none, st0))).bind _
        rw [ProbComp.eval_pure, PMF.pure_bind]; simp
      rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩
      · exact hnone
      · exact hnone
      · uc_norm [handle_prot_deliverTo1 prot κ {0}]
        refine congrArg (PMF.bind _) (funext fun (m₁, st₁') => ?_)
        simp only [show (t + 1 < prot.rounds κ) ↔ 0 < rem by omega]
        refine (noGuess1_hit_eq_runUntilTestPwd sid pw
          (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') comp'
          (fun (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State) y =>
            matchNoGuessTail sid pw prot S₁ κ rem (t + 1) st₁' x.2 y)
          (fun ⟨_, stS''⟩ s'' c'' =>
            matchNoGuessTail_hit sid pw prot S₁ κ rem (t + 1) st₁' stS'' s'' c'')
          (fun ⟨_, stS''⟩ c'' =>
            matchNoGuessTail_int sid pw prot S₁ κ rem (t + 1) st₁' stS'' c'')).trans ?_
        by_cases hpos : 0 < rem
        · have hr1 : ((corruptRouter {0} (prot.toProtocol κ {0})).handle
              (.inr (.inr .readMsg1))).run
              ((s₁, .waiting sid (t + 1) (some m₁) st₁') :
                (corruptRouter {0} (prot.toProtocol κ {0})).State) =
              pure (.inr (.msg1 (some m₁)), (s₁, .waiting sid (t + 1) (some m₁) st₁')) := rfl
          uc_norm [hpos, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, hr1]
          refine congrArg (PMF.bind _) (funext fun x => ?_)
          rcases x with g | ⟨⟨_, stS''⟩, comp''⟩
          · let R := corruptRouter {0} (prot.toProtocol κ {0})
            let st0 : R.State := (s₁, PAKEP1State.waiting sid (t + 1) (some m₁) st₁')
            rw [show (corruptRouter {0} (prot.toProtocol κ {0})).runFrom
              (pure (some g)) (s₁, PAKEP1State.waiting sid (t + 1) (some m₁) st₁') =
              pure (some g, st0) from Machine.runFrom_pure R (some g) st0]
            exact (show PMF.pure (decide (g = pw)) =
              (ProbComp.eval (pure (some g, st0))).bind
                (fun a => PMF.pure (decide (a.1 = some pw))) by
              rw [ProbComp.eval_pure, PMF.pure_bind]; simp)
          · have ih := matchNoGuessTail_eq_extractLoop prot sid pw S₁ κ rem (t + 1)
              st₁' stS'' comp'' (some m₁) s₁ (by omega)
            uc_norm [hpos, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind] at ih
            exact ih
        · have hrem0 : rem = 0 := by omega
          subst hrem0
          have hr1 : ∀ k?, ((corruptRouter {0} (prot.toProtocol κ {0})).handle
              (.inr (.inr .readMsg1))).run
              ((s₁, .done sid (some m₁) k?) :
                (corruptRouter {0} (prot.toProtocol κ {0})).State) =
              pure (.inr (.msg1 (some m₁)), (s₁, .done sid (some m₁) k?)) := fun _ => rfl
          uc_norm [hpos, hr1, matchNoGuessTail, pakeExtractLoop]
          have hc : ∀ k?, (runUntilTestPwd sid (((S₁ κ {1}).handle
              (.inr (.deliverTo0 m₁))).run stS') comp').eval.bind (fun
              | .inl g => PMF.pure (decide (g = pw))
              | .inr _ => PMF.pure false) =
            (Machine.closeProgram ((corruptRouter {0} (prot.toProtocol κ {0})).runFrom
              (do
                match ← ProbOracleComp.sample (runUntilTestPwd sid
                  (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') comp') with
                | .inl g => pure (some g)
                | .inr _ => pure none)
              ((s₁, PAKEP1State.done sid (some m₁) k?) :
                (corruptRouter {0} (prot.toProtocol κ {0})).State))).eval.bind
              (fun a => PMF.pure (decide (a.1 = some pw))) := fun k? => by
            let R := corruptRouter {0} (prot.toProtocol κ {0})
            let st0 : R.State := (s₁, PAKEP1State.done sid (some m₁) k?)
            uc_norm []
            refine congrArg (PMF.bind _) (funext fun x => ?_)
            rcases x with g | ⟨⟨_, _⟩, _⟩
            · rw [show R.runFrom (pure (some g)) st0 = pure (some g, st0) from
                Machine.runFrom_pure R (some g) st0]
              change _ = (ProbComp.eval (pure (some g, st0))).bind _
              rw [ProbComp.eval_pure, PMF.pure_bind]; simp
            · rw [show R.runFrom (pure (none : Option (List Bool))) st0 = pure (none, st0) from
                Machine.runFrom_pure R none st0]
              change _ = (ProbComp.eval (pure (none, st0))).bind _
              rw [ProbComp.eval_pure, PMF.pure_bind]; simp
          have hL : (runUntilTestPwd sid (((S₁ κ {1}).handle
              (.inr (.deliverTo0 m₁))).run stS') comp').eval.bind (fun
              | .inl g => PMF.pure (decide (g = pw))
              | .inr _ => PMF.pure false) =
            (prot.finish1 κ st₁').eval.bind (fun k? =>
              (Machine.closeProgram ((corruptRouter {0} (prot.toProtocol κ {0})).runFrom
                (do
                  match ← ProbOracleComp.sample (runUntilTestPwd sid
                    (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') comp') with
                  | .inl g => pure (some g)
                  | .inr _ => pure none)
                ((s₁, PAKEP1State.done sid (some m₁) k?) :
                  (corruptRouter {0} (prot.toProtocol κ {0})).State))).eval.bind
                (fun a => PMF.pure (decide (a.1 = some pw)))) :=
            (PMF.bind_const (prot.finish1 κ st₁').eval _).symm.trans
              (congrArg (PMF.bind (prot.finish1 κ st₁').eval) (funext hc))
          refine (congrArg (PMF.bind (runUntilTestPwd sid
            (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') comp').eval)
            (funext fun x => ?_)).trans (by
              uc_norm [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_map, PMF.bind_map,
                Function.comp_def] at hL
              uc_norm [Bool.false_eq_true, ↓reduceIte, hr1, ProbComp.eval_map,
                ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map, Function.comp_def]
              refine hL.trans (congrArg (PMF.bind _) (funext fun k? =>
                congrArg (PMF.bind _) (funext fun a => by
                  rcases a with g | ⟨⟨_, _⟩, _⟩ <;> rfl))))
          cases x with
          | inl _ => rfl
          | inr _ => rfl
      · dsimp only; exact hnone
      · dsimp only; exact hnone

private theorem closeEval_fpake_newSession_corrupt1
    (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (S₁ : PlainPAKESim Msg Key) (κ : ℕ) (pw : List Bool)
    (sA : (liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})).State) :
    Machine.closeEval
      (((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).handle
        (Sum.inl (0, PAKEInput.newSession sid pw))).run
        (sA, ({ secParam := κ, corrupt0 := false, corrupt1 := true } : PAKEState Key))) =
      PMF.pure ((none : execSpec 2 PAKEInput (PAKEOutput Key)
          (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
          (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))
          (Sum.inl (0, PAKEInput.newSession sid pw))),
        (sA, ({ secParam := κ, corrupt0 := false, corrupt1 := true,
                sessions := [({ party := 0, sid := sid },
                  { password := pw, status := .fresh, key := none })] } : PAKEState Key))) := by
  let M := liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})
  let P := corruptRouter {1} ((fpake sampleKey).toProtocol κ {1})
  let sF0 : P.State := { secParam := κ, corrupt0 := false, corrupt1 := true }
  let sF1 : P.State :=
    { secParam := κ, corrupt0 := false, corrupt1 := true,
      sessions := [({ party := 0, sid := sid },
        { password := pw, status := .fresh, key := none })] }
  let q0 : Sum (Fin 2 × PAKEInput) (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg)) :=
    Sum.inl (0, PAKEInput.newSession sid pw)
  let r0 : execSpec 2 PAKEInput (PAKEOutput Key) (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
    (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg)) q0 := none
  have h1 := Machine.closeEval_comp_handle M P q0 sA sF0
  have h2 : Machine.closeEval (P.runFrom ((M.handle q0).run sA) sF0) =
      PMF.pure ((r0, sA), sF1) := by
    have hM : (M.handle q0).run sA =
        (ProbOracleComp.query (Sum.inl (0, PAKEInput.newSession sid pw)) :
          ProbOracleComp (protocolSpec 2 PAKEInput (PAKEOutput Key)
            (RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (RoutedNetR (PAKEOutput Key) PAKEBackR)) _)
          >>= fun r => pure (r, sA) :=
      liftAdversary_handle_inl (S₁ κ {1}) (0, PAKEInput.newSession sid pw) sA
    have hP : (P.handle (Sum.inl (0, PAKEInput.newSession sid pw))).run sF0 =
        ProbOracleComp.sample (pure (r0, sF1)) := by
      simp [P, corruptRouter_handle_inl_of_notMem _ _
        (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
        IdealFunctionality.toProtocol, fpake, fpakeOnInput, PAKEState.isCorrupt,
        PAKEState.getRecord, PAKEState.setRecord, StateT.run,
        Cslib.ForMathlib.List.upsertAssoc, sF0, sF1, r0]
      rfl
    rw [hM, Machine.runFrom_bind P, Machine.runFrom_query P, hP, Machine.closeEval_bind]
    simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
  exact h1.trans (by
    rw [h2]
    change PMF.bind (PMF.pure ((r0, sA), sF1)) (PMF.pure ∘ Equiv.prodAssoc _ _ _) = _
    rw [PMF.pure_bind]; rfl)

/-- Ideal `C = {1}` `pakeMatchEnv` success probability is bounded by real `C = {0}`
`pakeExtractEnv` success probability plus `epsKey`. -/
theorem succProbability_exec_fpake_pakeMatchEnv_le [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) (z₁ z₀ : List Bool)
    {εKey : ℝ≥0} (hKey : ∀ k, (sampleKey κ).eval k ≤ εKey) :
    Game.succProbability (exec (fpake sampleKey).toProtocol S₁ {1}
      (pakeMatchEnv prot samplePwd sid) κ z₁).eval ≤
    Game.succProbability (exec prot.toProtocol (dummyAdversary 2 _ _) {0}
      (pakeExtractEnv prot.rounds samplePwd sid S₁) κ z₀).eval + εKey := by
  refine ENNReal.coe_le_coe.mp ?_
  simp only [ENNReal.coe_add, Game.coe_succProbability_ennreal]
  have h1 : (exec (fpake sampleKey).toProtocol S₁ {1} (pakeMatchEnv prot samplePwd sid) κ z₁).eval =
      (samplePwd κ).eval.bind fun pw => (S₁ κ {1}).init.eval.bind fun stS =>
        (prot.init1 κ sid pw).eval.bind fun st₁ =>
          (hydrate0 sampleKey κ sid pw (.fresh, false)).bind fun sF =>
            (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
              (pakeMatchTail prot sid κ (prot.rounds κ) 0 st₁) (stS, sF))).map Prod.fst := by
    let M := liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})
    let E := execMachine (fpake sampleKey).toProtocol S₁ κ {1}
    let sInit : (corruptRouter {1} ((fpake sampleKey).toProtocol κ {1})).State :=
      { secParam := κ, corrupt0 := false, corrupt1 := true }
    have hexec : (exec (fpake sampleKey).toProtocol S₁ {1}
        (pakeMatchEnv prot samplePwd sid) κ z₁).eval =
        E.init.eval.bind fun s0 =>
          PMF.map Prod.fst (Machine.closeEval (E.runFrom (pakeMatchEnv prot samplePwd sid κ z₁)
            s0)) := by
      simp only [exec, Machine.run, Machine.link, Machine.closeEval, Machine.closeProgram_bind,
        Machine.closeProgram_sample, Machine.closeProgram_map, ProbComp.eval_bind,
        ProbComp.eval_map, E]
    have hinit : E.init.eval = PMF.map (fun (stS : M.State) => ((stS, sInit) : E.State))
        (S₁ κ {1}).init.eval := by
      simp only [E, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fpake, sInit, pure_bind,
        ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
    rw [hexec, hinit]
    refine (PMF.bind_map (S₁ κ {1}).init.eval
      (fun (stS : M.State) => ((stS, sInit) : E.State)) _).trans ?_
    simp only [pakeMatchEnv, Machine.runFrom_bind E, Machine.runFrom_sample E,
      Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.map_bind,
      PMF.bind_map]
    refine (PMF.bind_comm (S₁ κ {1}).init.eval (samplePwd κ).eval _).trans ?_
    refine congrArg (PMF.bind (samplePwd κ).eval) (funext fun pw => ?_)
    refine congrArg (PMF.bind (S₁ κ {1}).init.eval) (funext fun (stS : M.State) => ?_)
    dsimp only [Function.comp_def]
    let s0 : E.State := (stS, sInit)
    let sF1 : (corruptRouter {1} ((fpake sampleKey).toProtocol κ {1})).State :=
      { secParam := κ, corrupt0 := false, corrupt1 := true,
        sessions := [({ party := 0, sid := sid },
          { password := pw, status := .fresh, key := none })] }
    let s1 : E.State := (stS, sF1)
    have hq : Machine.closeEval (E.runFrom (queryParty 0 (PAKEInput.newSession sid pw)) s0) =
        PMF.pure (none, s1) := by
      have hc1 := closeEval_fpake_newSession_corrupt1 sampleKey sid S₁ κ pw stS
      have hrf : E.runFrom (queryParty 0 (PAKEInput.newSession sid pw)) s0 =
          ((E.handle (Sum.inl (0, PAKEInput.newSession sid pw))).run s0) >>=
            fun x => E.runFrom (pure x.1) x.2 :=
        Machine.runFrom_query E (Sum.inl (0, PAKEInput.newSession sid pw)) s0
      rw [hrf, Machine.closeEval_bind, hc1]
      refine (PMF.pure_bind _ _).trans ?_
      rw [Machine.runFrom_pure E, Machine.closeEval_pure]
      rfl
    rw [show (Machine.closeEval (E.runFrom (queryParty 0 (PAKEInput.newSession sid pw))
        (stS, sInit))) =
        Machine.closeEval (E.runFrom (queryParty 0 (PAKEInput.newSession sid pw)) s0) from rfl,
      hq, PMF.pure_bind]
    simp only [PMF.map_bind, hydrate0, hydrateKey0, mkState0, Bool.false_eq_true, ↓reduceIte,
      PMF.pure_map, PMF.pure_bind, pakeMatchTail, ← Machine.closeEval_bind]
    exact congrArg (PMF.bind (prot.init1 κ sid pw).eval) (funext fun st₁ =>
      congrArg (fun p => PMF.map Prod.fst (Machine.closeEval p))
        (Machine.runFrom_bind E (pakeMatchLoop prot κ (prot.rounds κ) 0 st₁)
          (fun
            | some st₁' => do
              let out₀ ← queryParty 0 (PAKEInput.poll sid)
              let k₁? ← ProbOracleComp.sample (prot.finish1 κ st₁')
              return match k₁?, out₀ with
                | some k₁, some (.key k₀) => decide (k₀ = k₁) | _, _ => false
            | none => pure false) s1).symm)
  have h2 : (exec prot.toProtocol (dummyAdversary 2 _ _) {0}
      (pakeExtractEnv prot.rounds samplePwd sid S₁) κ z₀).eval =
      (samplePwd κ).eval.bind fun pw => (S₁ κ {1}).init.eval.bind fun stS =>
        (prot.init1 κ sid pw).eval.bind fun st₁ =>
          matchNoGuessTail sid pw prot S₁ κ (prot.rounds κ) 0 st₁ stS (.fresh, false, false) := by
    uc_norm [exec_dummyAdversary, Machine.run, Machine.link, pakeExtractEnv]
    let sInit0 : (corruptRouter {0} (prot.toProtocol κ {0})).State := (.idle, .idle)
    rw [show (corruptRouter {0} (prot.toProtocol κ {0})).init.eval = PMF.pure sInit0 from rfl,
      PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun pw => ?_)
    rw [show sInit0 = ((.idle, .idle) : (corruptRouter {0} (prot.toProtocol κ {0})).State)
        from rfl, handle_prot_newSession1 prot κ {0} (by decide)]
    uc_norm []
    rw [PMF.bind_comm]; refine congrArg (PMF.bind _) (funext fun st₁ => ?_)
    have h0 := matchNoGuessTail_eq_extractLoop prot sid pw S₁ κ (prot.rounds κ) 0 st₁
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun stS => ?_)
    have h0' := h0 stS false none .idle (Nat.zero_add _)
    uc_norm [] at h0'
    exact h0'.symm
  rw [h1, h2]
  have hε : (εKey : ℝ≥0∞) =
      ∑' pw, (samplePwd κ).eval pw * (∑' stS, (S₁ κ {1}).init.eval stS *
        ∑' st₁, (prot.init1 κ sid pw).eval st₁ * (εKey : ℝ≥0∞)) := by
    have h1' : ∀ (pw : List Bool) (stS : (S₁ κ {1}).State),
        ∑' st₁, (prot.init1 κ sid pw).eval st₁ * (εKey : ℝ≥0∞) = εKey :=
      fun _ _ => by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have h2' : ∀ (pw : List Bool),
        ∑' stS, (S₁ κ {1}).init.eval stS * (εKey : ℝ≥0∞) = εKey :=
      fun _ => by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    refine Eq.trans ?_ (tsum_congr fun pw => congrArg ((samplePwd κ).eval pw * ·)
      ((h2' pw).symm.trans (tsum_congr fun stS =>
        congrArg ((S₁ κ {1}).init.eval stS * ·) (h1' pw stS).symm)))
    exact (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] :
      ∑' pw, (samplePwd κ).eval pw * (εKey : ℝ≥0∞) = εKey).symm
  rw [PMF.bind_apply, PMF.bind_apply, hε, ← tsum_add]
  refine tsum_le_tsum fun pw => ?_
  simp only [PMF.bind_apply]
  rw [← mul_add, ← tsum_add]; refine mul_le_mul_right (tsum_le_tsum fun stS => ?_) _
  rw [← mul_add, ← tsum_add]; refine mul_le_mul_right (tsum_le_tsum fun st₁ => ?_) _
  rw [← mul_add]
  exact mul_le_mul_right (pakeMatchTail_fpake_le_noGuess prot sampleKey sid pw S₁ κ
    hKey (prot.rounds κ) 0 st₁ stS .fresh false PAKEStatus.noConfusion) _

end IdealMatchBound

/-! ### 5. Quantitative trade-off and impossibility theorems -/

section Impossibility
variable {State0 State1 Msg Key : Type}

/-- **Quantitative plain-model UC PAKE trade-off:** honest key agreement is bounded by
`2 * epsPwd + epsKey + adv1 + adv0`. -/
theorem acceptProb_le_two_pwd_add_key_add_advantage [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (S₁ S₀ : PlainPAKESim Msg Key) (κ : ℕ) (z : List Bool)
    {εPwd εKey : ℝ≥0}
    (hPwd : ∀ pw, (samplePwd κ).eval pw ≤ εPwd)
    (hKey : ∀ k, (sampleKey κ).eval k ≤ εKey) :
    prot.acceptProb samplePwd sid κ ≤
      2 * εPwd + εKey +
      advantage prot.toProtocol (fpake sampleKey).toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (pakeMatchEnv prot samplePwd sid) κ z +
      advantage prot.toProtocol (fpake sampleKey).toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (pakeExtractEnv prot.rounds samplePwd sid S₁) κ z := by
  have h1 : prot.acceptProb samplePwd sid κ ≤
      Game.succProbability (exec (fpake sampleKey).toProtocol S₁ {1}
        (pakeMatchEnv prot samplePwd sid) κ z).eval +
      advantage prot.toProtocol (fpake sampleKey).toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (pakeMatchEnv prot samplePwd sid) κ z := by
    rw [PlainPAKEProtocol.acceptProb, ← eval_exec_real_pakeMatchEnv prot samplePwd sid κ z]
    exact Game.succProbability_le_add_of_advantage_le le_rfl
  have h2 := succProbability_exec_fpake_pakeMatchEnv_le prot samplePwd sampleKey sid S₁ κ z z hKey
  have h3 : Game.succProbability (exec prot.toProtocol (dummyAdversary 2 _ _) {0}
        (pakeExtractEnv prot.rounds samplePwd sid S₁) κ z).eval ≤
      Game.succProbability (exec (fpake sampleKey).toProtocol S₀ {0}
        (pakeExtractEnv prot.rounds samplePwd sid S₁) κ z).eval +
      advantage prot.toProtocol (fpake sampleKey).toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (pakeExtractEnv prot.rounds samplePwd sid S₁) κ z :=
    Game.succProbability_le_add_of_advantage_le le_rfl
  have hno : ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      (do
        let stS ← ProbOracleComp.sample (S₁ κ {1}).init
        pakeExtractLoop sid S₁ κ (prot.rounds κ) stS false) := by
    have hloop : ∀ rem stS comp, ProbOracleComp.QueriesSatisfy
        (Sum.elim (fun _ => False) (fun _ => True))
        (pakeExtractLoop sid S₁ κ rem stS comp) := by
      intro rem; induction rem with
      | zero => intro _ _; exact .pure _
      | succ _ ih =>
        intro stS comp; dsimp only [pakeExtractLoop]
        refine .bind (ProbOracleComp.QueriesSatisfy.sample _) fun
          | .inl _ => .pure _
          | .inr ((r₀, stS'), comp') => by
            rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try exact .pure _
            refine .bind (ProbOracleComp.QueriesSatisfy.query trivial) fun _ =>
              .bind (ProbOracleComp.QueriesSatisfy.query trivial) fun r₁ => ?_
            rcases r₁ with _ | ⟨_ | (_ | m₁) | _⟩ <;> try exact .pure _
            exact .bind (ProbOracleComp.QueriesSatisfy.sample _) fun
              | .inl _ => .pure _
              | .inr ((_, stS''), comp'') => ih stS'' comp''
    exact .bind (ProbOracleComp.QueriesSatisfy.sample _) fun stS => hloop _ stS false
  have h4 := fpake_single_guess_secrecy_corrupt0 sampleKey samplePwd sid S₀
    (fun κ' _ => do
      let stS ← ProbOracleComp.sample (S₁ κ' {1}).init
      pakeExtractLoop sid S₁ κ' (prot.rounds κ') stS false) κ z hno hPwd
  have heq_ext : pakeExtractEnv prot.rounds samplePwd sid S₁ =
      pakeGuessEnv samplePwd sid (fun κ' _ => do
        let stS ← ProbOracleComp.sample (S₁ κ' {1}).init
        pakeExtractLoop sid S₁ κ' (prot.rounds κ') stS false) := by
    funext κ' z'; simp [pakeExtractEnv, pakeGuessEnv]
  rw [heq_ext] at h2 h3 ⊢
  rw [← NNReal.coe_le_coe] at h1 h2 h3 h4 ⊢
  push_cast at h1 h2 h3 h4 ⊢; linarith

/-- Concrete `Game.IndistinguishableWithin` lower bound for plain-model UC PAKE. -/
theorem acceptProb_le_of_indistinguishableWithin [DecidableEq Key]
    {prot : PlainPAKEProtocol State0 State1 Msg Key}
    {samplePwd : ℕ → ProbComp (List Bool)} {sampleKey : ℕ → ProbComp Key}
    {sid : PAKESessionId} {S₁ S₀ : PlainPAKESim Msg Key}
    {κ pPwd pInit pStep pFin tS : ℕ} (z : List Bool)
    {εPwd εKey : ℝ≥0} {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (hPwdProb : ∀ pw, (samplePwd κ).eval pw ≤ εPwd)
    (hKeyProb : ∀ k, (sampleKey κ).eval k ≤ εKey)
    (hPwdB : (samplePwd κ).IsQueryBounded pPwd)
    (hInit : ∀ pw, (prot.init1 κ sid pw).IsQueryBounded pInit)
    (hStep : ∀ t st m, (prot.step1 κ t st m).IsQueryBounded pStep)
    (hFin : ∀ st, (prot.finish1 κ st).IsQueryBounded pFin)
    (hS : (S₁ κ {1}).IsBounded tS)
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 PAKEInput (PAKEOutput Key)
        (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
        (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))) κ' =>
        (exec prot.toProtocol (dummyAdversary 2 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec (fpake sampleKey).toProtocol S₁ {1} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₁)
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 PAKEInput (PAKEOutput Key)
        (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
        (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))) κ' =>
        (exec prot.toProtocol (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec (fpake sampleKey).toProtocol S₀ {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₀) :
    prot.acceptProb samplePwd sid κ ≤
      2 * εPwd + εKey +
      ε₁ κ (pPwd + pInit + pFin + prot.rounds κ * (pStep + 2) + 2) +
      ε₀ κ (pPwd + tS + 1 + prot.rounds κ * (2 * tS + 2)) :=
  (acceptProb_le_two_pwd_add_key_add_advantage prot samplePwd sampleKey sid S₁ S₀ κ z
    hPwdProb hKeyProb).trans (add_le_add
    (add_le_add le_rfl (h1 κ _ _ (isQueryBounded_pakeMatchEnv prot hPwdB hInit hStep hFin z)))
    (h0 κ _ _ (isQueryBounded_pakeExtractEnv prot.rounds sid hPwdB hS z)))

/-- Concrete impossibility against the dummy adversary (`EmulatesDummyWithin`). -/
theorem not_emulatesDummyWithin_fpake [DecidableEq Key]
    {prot : PlainPAKEProtocol State0 State1 Msg Key} {R : ℕ} (hR : ∀ κ, prot.rounds κ ≤ R)
    {samplePwd : ℕ → ProbComp (List Bool)} {sampleKey : ℕ → ProbComp Key}
    {sid : PAKESessionId} {pPwd pL pD : Polynomial ℕ}
    (hPwdB : ∀ κ, (samplePwd κ).IsQueryBounded (pPwd.eval κ))
    (hL : ∀ κ, prot.LocalBounded κ (pL.eval κ))
    (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {εPwd εKey : ℝ≥0}
    (hPwdProb : ∀ pw, (samplePwd κ).eval pw ≤ εPwd)
    (hKeyProb : ∀ k, (sampleKey κ).eval k ≤ εKey)
    (hgap : 2 * εPwd + εKey + ε (pPwd + pL + pL + Polynomial.C R * (pL + 2) + 2) κ +
        ε (pPwd + pD + 1 + Polynomial.C R * (2 * pD + 2)) κ <
      prot.acceptProb samplePwd sid κ) :
    ¬ EmulatesDummyWithin prot.toProtocol (fpake sampleKey).toProtocol pD ε := by
  rintro ⟨S, hS_poly, hadv⟩
  refine not_lt_of_ge ?_ hgap
  grw [acceptProb_le_two_pwd_add_key_add_advantage prot samplePwd sampleKey sid S S κ []
      hPwdProb hKeyProb,
    hadv {1} _ _ (pakeMatchEnv_polyBounded prot hR hPwdB hL) κ [],
    hadv {0} _ _ (pakeExtractEnv_polyBounded hR sid hPwdB (fun κ' => hS_poly κ' {1})) κ []]

/-- Concrete impossibility of UC PAKE (`RealizesWithin`). -/
theorem not_realizesWithin_fpake [DecidableEq Key]
    {prot : PlainPAKEProtocol State0 State1 Msg Key} {R : ℕ} (hR : ∀ κ, prot.rounds κ ≤ R)
    {samplePwd : ℕ → ProbComp (List Bool)} {sampleKey : ℕ → ProbComp Key}
    {sid : PAKESessionId} {pPwd pL g : Polynomial ℕ}
    (hPwdB : ∀ κ, (samplePwd κ).IsQueryBounded (pPwd.eval κ))
    (hL : ∀ κ, prot.LocalBounded κ (pL.eval κ))
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {εPwd εKey : ℝ≥0}
    (hPwdProb : ∀ pw, (samplePwd κ).eval pw ≤ εPwd)
    (hKeyProb : ∀ k, (sampleKey κ).eval k ≤ εKey)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      2 * εPwd + εKey + ε 1 (pPwd + pL + pL + Polynomial.C R * (pL + 2) + 2) κ +
        ε 1 (pPwd + pD + 1 + Polynomial.C R * (2 * pD + 2)) κ <
      prot.acceptProb samplePwd sid κ) :
    ¬ RealizesWithin prot.toProtocol (fpake sampleKey) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨hg, hd⟩ =>
    not_emulatesDummyWithin_fpake hR hPwdB hL (ε 1) κ hPwdProb hKeyProb (hgap pD hg) hd

/-- Asymptotic impossibility of plain-model UC PAKE against `fpake sampleKey`. -/
theorem not_realizes_fpake [DecidableEq Key]
    {prot : PlainPAKEProtocol State0 State1 Msg Key} {R : ℕ} (hR : ∀ κ, prot.rounds κ ≤ R)
    {samplePwd : ℕ → ProbComp (List Bool)} {sampleKey : ℕ → ProbComp Key}
    {sid : PAKESessionId} {pPwd pL : Polynomial ℕ}
    (hPwdB : ∀ κ, (samplePwd κ).IsQueryBounded (pPwd.eval κ))
    (hL : ∀ κ, prot.LocalBounded κ (pL.eval κ))
    {εPwd εKey : ℕ → ℝ≥0}
    (hPwdProb : ∀ κ pw, (samplePwd κ).eval pw ≤ εPwd κ)
    (hKeyProb : ∀ κ k, (sampleKey κ).eval k ≤ εKey κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      2 * εPwd κ + εKey κ + c ≤ prot.acceptProb samplePwd sid κ) :
    ¬ Realizes prot.toProtocol (fpake sampleKey) := by
  intro hreal
  obtain ⟨S, pD, hS_poly, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (pPwd + pL + pL + Polynomial.C R * (pL + 2) + 2)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (pPwd + pD + 1 + Polynomial.C R * (2 * pD + 2))
  have ht : Filter.Tendsto (fun κ => ε₁ κ + ε₀ κ) Filter.atTop (nhds 0) := by
    simpa using (hε₁_neg.add hε₀_neg) 0
  obtain ⟨κ, hκ_c, hκ_lt⟩ := (hcomplete.and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ (add_lt_add_left hκ_lt (2 * εPwd κ + εKey κ))
  rw [add_comm] at hκ_c
  grw [hκ_c, acceptProb_le_two_pwd_add_key_add_advantage prot samplePwd sampleKey sid S S κ []
      (hPwdProb κ) (hKeyProb κ),
    hε₁ {1} _ (pakeMatchEnv_polyBounded prot hR hPwdB hL) κ [],
    hε₀ {0} _ (pakeExtractEnv_polyBounded hR sid hPwdB (fun κ' => hS_poly κ' {1})) κ []]
  exact le_of_eq (by ac_rfl)

private theorem eval_uniformBits_le (n : ℕ) (w : List Bool) :
    (BitString.uniformBits n).eval w ≤ ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [BitString.eval_uniformBits]
  have h := BitString.uniformList_apply_le n w
  simpa only [ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat,
    one_div] using h

/-- Asymptotic impossibility of plain-model UC PAKE against `fpakeUniform keyLen`. -/
theorem not_realizes_fpakeUniform
    {prot : PlainPAKEProtocol State0 State1 Msg (List Bool)} {R : ℕ} (hR : ∀ κ, prot.rounds κ ≤ R)
    {pwLen keyLen : ℕ → ℕ} {sid : PAKESessionId} {pL : Polynomial ℕ}
    (hL : ∀ κ, prot.LocalBounded κ (pL.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      2 * ((2 : ℝ≥0) ^ pwLen κ)⁻¹ + ((2 : ℝ≥0) ^ keyLen κ)⁻¹ + c ≤
        prot.acceptProb (fun κ' => BitString.uniformBits (pwLen κ')) sid κ) :
    ¬ Realizes prot.toProtocol (fpakeUniform keyLen) :=
  not_realizes_fpake hR (pPwd := 1)
    (fun κ => by simpa only [Polynomial.eval_one] using
      BitString.uniformBits_isQueryBounded (pwLen κ)) hL
    (fun κ => eval_uniformBits_le (pwLen κ)) (fun κ => eval_uniformBits_le (keyLen κ)) hc hcomplete

/-- No perfectly complete plain-model PAKE with constant round bound and polynomial local call
budget UC-realizes `fpakeUniform keyLen` whenever `2 <= pwLen k` and `2 <= keyLen k` eventually. -/
theorem not_realizes_fpakeUniform_of_perfectlyComplete
    {prot : PlainPAKEProtocol State0 State1 Msg (List Bool)} {R : ℕ} (hR : ∀ κ, prot.rounds κ ≤ R)
    {pwLen keyLen : ℕ → ℕ} {sid : PAKESessionId} {pL : Polynomial ℕ}
    (hL : ∀ κ, prot.LocalBounded κ (pL.eval κ))
    (hpw : ∀ᶠ κ in Filter.atTop, 2 ≤ pwLen κ) (hkey : ∀ᶠ κ in Filter.atTop, 2 ≤ keyLen κ)
    (hcomp : prot.PerfectlyComplete (fun κ' => BitString.uniformBits (pwLen κ')) sid) :
    ¬ Realizes prot.toProtocol (fpakeUniform keyLen) := by
  refine not_realizes_fpakeUniform hR (pwLen := pwLen) (sid := sid) hL
    (c := (4 : ℝ≥0)⁻¹) (by positivity) ?_
  filter_upwards [hpw, hkey] with κ hpwκ hkeyκ
  rw [hcomp κ]
  have hp : ((2 : ℝ≥0) ^ pwLen κ)⁻¹ ≤ (4 : ℝ≥0)⁻¹ :=
    inv_anti₀ (by positivity) (by
      exact_mod_cast (show 4 ≤ 2 ^ pwLen κ from le_trans (by decide)
        (Nat.pow_le_pow_right (by decide) hpwκ)))
  have hk : ((2 : ℝ≥0) ^ keyLen κ)⁻¹ ≤ (4 : ℝ≥0)⁻¹ :=
    inv_anti₀ (by positivity) (by
      exact_mod_cast (show 4 ≤ 2 ^ keyLen κ from le_trans (by decide)
        (Nat.pow_le_pow_right (by decide) hkeyκ)))
  calc 2 * ((2 : ℝ≥0) ^ pwLen κ)⁻¹ + ((2 : ℝ≥0) ^ keyLen κ)⁻¹ + (4 : ℝ≥0)⁻¹
      ≤ 2 * (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ :=
        add_le_add (add_le_add (mul_le_mul_right hp 2) hk) le_rfl
    _ = 1 := by norm_num

end Impossibility

/-! ### 6. Non-vacuous finite witnesses -/

private def plaintextPAKE (keyLen : ℕ → ℕ) :
    PlainPAKEProtocol (List Bool × Option (List Bool)) (Option (List Bool) × Option (List Bool))
      (List Bool) (List Bool) where
  rounds _ := 1
  init0 _ _ pw := pure (pw, none)
  init1 _ _ pw := pure (some pw, none)
  send0 _ _ st := pure (st.1, st)
  step1 κ _ st m₀ :=
    if st.1 == some m₀ then (fun k => (k, (st.1, some k))) <$> BitString.uniformBits (keyLen κ)
    else pure ([], (st.1, none))
  recv0 _ _ st m₁ := pure (st.1, some m₁)
  finish0 _ st := pure st.2
  finish1 _ st := pure st.2

private theorem plaintextPAKE_localBounded (keyLen : ℕ → ℕ) (κ : ℕ) :
    (plaintextPAKE keyLen).LocalBounded κ 1 := by
  refine ⟨fun _ _ => .pure _ _, fun _ _ => .pure _ _, fun _ _ => .pure _ _,
    fun _ st m₀ => ?_, fun _ _ _ => .pure _ _, fun _ => .pure _ _, fun _ => .pure _ _⟩
  dsimp only [plaintextPAKE]; split_ifs
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (BitString.uniformBits_isQueryBounded _)
  · exact .pure _ _

private theorem plaintextPAKE_perfectlyComplete (pwLen keyLen : ℕ → ℕ) (sid : PAKESessionId) :
    (plaintextPAKE keyLen).PerfectlyComplete (fun κ => BitString.uniformBits (pwLen κ)) sid := by
  intro κ
  refine Game.succProbability_eq_one_iff.mpr ?_
  simp only [PlainPAKEProtocol.acceptGame, PlainPAKEProtocol.honestLoop, plaintextPAKE,
    ProbComp.eval_bind, ProbComp.eval_pure, beq_iff_eq, PMF.pure_bind, PMF.bind_bind,
    Option.some.injEq, ↓reduceIte, ProbComp.eval_map, BitString.eval_uniformBits, PMF.bind_map]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun pw _ => ?_).trans
    (PMF.bind_const _ _)
  exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => by
    ext b; cases b <;> simp).trans (PMF.bind_const _ _)

/-- Non-vacuity witness: the `1`-round plaintext-password protocol is perfectly complete with
unit local call budget, yet cannot UC-realize `fpakeUniform (fun k => k + 2)`. -/
private example :
    ¬ Realizes (plaintextPAKE (fun κ => κ + 2)).toProtocol (fpakeUniform (fun κ => κ + 2)) :=
  not_realizes_fpakeUniform_of_perfectlyComplete (R := 1) (fun _ => le_rfl)
    (pwLen := fun κ => κ + 2) (sid := ⟨[]⟩) (pL := 1)
    (fun κ => by simpa only [Polynomial.eval_one] using plaintextPAKE_localBounded _ κ)
    (Filter.Eventually.of_forall fun κ => by omega)
    (Filter.Eventually.of_forall fun κ => by omega)
    (plaintextPAKE_perfectlyComplete _ _ ⟨[]⟩)

/-- Concrete `acceptProb_le_of_indistinguishableWithin` witness at `k = 0`, `pwLen = keyLen = 2`:
`plaintextPAKE` cannot be indistinguishable from `fpakeUniform` with error `1 / 16` on both sides
(`2 / 4 + 1 / 4 + 1 / 16 + 1 / 16 = 7 / 8 < 1`). -/
private example (S₁ S₀ : PlainPAKESim (List Bool) (List Bool)) (hS : (S₁ 0 {1}).IsBounded 1) :
    ¬ (Game.IndistinguishableWithin
        (fun (Z : Environment 2 PAKEInput (PAKEOutput (List Bool))
          (RoutedNetQ 2 PAKEInput (PlainPAKENetQ (List Bool)))
          (RoutedNetR (PAKEOutput (List Bool)) (PlainPAKENetR (List Bool)))) κ' =>
          (exec (plaintextPAKE (fun _ => 2)).toProtocol (dummyAdversary 2 _ _) {1} Z κ' []).eval)
        (fun Z κ' => (exec (fpakeUniform (fun _ => 2)).toProtocol S₁ {1} Z κ' []).eval)
        (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) (fun _ _ => (16 : ℝ≥0)⁻¹) ∧
      Game.IndistinguishableWithin
        (fun (Z : Environment 2 PAKEInput (PAKEOutput (List Bool))
          (RoutedNetQ 2 PAKEInput (PlainPAKENetQ (List Bool)))
          (RoutedNetR (PAKEOutput (List Bool)) (PlainPAKENetR (List Bool)))) κ' =>
          (exec (plaintextPAKE (fun _ => 2)).toProtocol (dummyAdversary 2 _ _) {0} Z κ' []).eval)
        (fun Z κ' => (exec (fpakeUniform (fun _ => 2)).toProtocol S₀ {0} Z κ' []).eval)
        (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) (fun _ _ => (16 : ℝ≥0)⁻¹)) := by
  rintro ⟨h1, h0⟩
  have hle := acceptProb_le_of_indistinguishableWithin
    (samplePwd := fun _ => BitString.uniformBits 2) (sid := ⟨[]⟩) (κ := 0) []
    (eval_uniformBits_le 2) (eval_uniformBits_le 2)
    (BitString.uniformBits_isQueryBounded 2)
    (fun _ => (plaintextPAKE_localBounded (fun _ => 2) 0).2.1 ⟨[]⟩ _)
    (plaintextPAKE_localBounded (fun _ => 2) 0).2.2.2.1
    (plaintextPAKE_localBounded (fun _ => 2) 0).2.2.2.2.2.2 hS h1 h0
  rw [plaintextPAKE_perfectlyComplete (fun _ => 2) (fun _ => 2) ⟨[]⟩ 0] at hle
  rw [← NNReal.coe_le_coe] at hle; push_cast at hle; norm_num at hle

end Cslib.Crypto.Protocols.UC.PAKE
