/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Definitions for Plain-Model Unauthenticated-Network Channel Impossibility

This module defines the plain-model two-party unauthenticated-network single-message channel
protocol interface `PlainChannelProtocol`, its UC wrappers `PlainChannelProtocol.toAuthProtocol`
(for `fauth`) and `PlainChannelProtocol.toSmtProtocol` (for `fsmt`) with independent per-party
initialization, empty initial network state, and preserved honest outputs, schedule runners
(`runDirectSched`, `runHonestSched`, `runForgeSched`, `runExtractSched`), honest delivery games
(`acceptOutGame`, `acceptGame`, `acceptProb`, `recvProb`), distinguishing environments
(`honestEnv`, `forgeEnv`, `mitmSubstEnv`, `extractSmtEnv`), and call/query budgets supporting
`CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.PlainChannelProtocol`, `PlainChannelNetQ`,
  `ChannelRelayDir`: plain-model unauthenticated-network two-party channel protocol interface,
  network queries, and relay directions.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.authInputToOp`, `smtInputToOp`,
  `PlainChannelProtocol.toProtocolOf`, `PlainChannelProtocol.toAuthProtocol`,
  `PlainChannelProtocol.toSmtProtocol`: UC protocol wrappers with independent `init0`/`init1` and
  empty initial network state.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.runDirectSched`,
  `PlainChannelProtocol.acceptOutGame`, `PlainChannelProtocol.acceptGame`,
  `PlainChannelProtocol.recvProb`, `PlainChannelProtocol.acceptProb`: direct schedule runner and
  honest delivery probabilities.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.runHonestSched`, `runForgeSched`,
  `runExtractSched`, `honestEnv`, `forgeEnv`, `mitmSubstEnv`, `extractSmtEnv`: passive honest,
  active impersonation, two-session MITM substitution, and active MITM extraction environments at
  `C = empty`.

## Main results

* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.PlainChannelProtocol.toProtocolOf_isBounded`,
  `PlainChannelProtocol.toProtocolOf_polyBounded`,
  `PlainChannelProtocol.toAuthProtocol_isBounded`,
  `PlainChannelProtocol.toAuthProtocol_polyBounded`,
  `PlainChannelProtocol.toSmtProtocol_isBounded`,
  `PlainChannelProtocol.toSmtProtocol_polyBounded`: per-activation and polynomial protocol budgets.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.acceptProb_add_recvProb_le_one`: disjoint
  receiver-output probability bound `acceptProb m0 + recvProb m0 m1 <= 1` for `m0 != m1`.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.isExtQueryBounded_honestEnv`,
  `isExtQueryBounded_forgeEnv`, `isExtQueryBounded_mitmSubstEnv`,
  `isExtQueryBounded_extractSmtEnv`: external query budgets.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.isQueryBounded_forgeEnv`,
  `isQueryBounded_mitmSubstEnv`, `isQueryBounded_extractSmtEnv`: total call budgets (private coins
  plus external queries).
-/

namespace Cslib.Crypto.Protocols.UC.ChannelImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal ENNReal

/-! ### Plain-model two-party unauthenticated-network channel protocol -/

/-- Plain-model two-party single-message channel protocol over an unauthenticated point-to-point
network, with independent per-party initializers `init0`, `init1` and no shared setup. Party input
`some m` encodes `send m` and `none` encodes `recv`. -/
public structure PlainChannelProtocol (S0 S1 Msg : Type) : Type where
  /-- Independent initialization sampler for sender `0`. -/
  init0 : ℕ → ProbComp S0
  /-- Independent initialization sampler for receiver `1`. -/
  init1 : ℕ → ProbComp S1
  /-- Party-port transition of sender `0` (`some m` = `send m`, `none` = `recv`). -/
  onInput0 : ℕ → Option (List Bool) → S0 → ProbComp (Option (List Bool) × S0)
  /-- Party-port transition of receiver `1` (`some m` = `send m`, `none` = `recv`). -/
  onInput1 : ℕ → Option (List Bool) → S1 → ProbComp (Option (List Bool) × S1)
  /-- Outgoing network-message step of sender `0`. -/
  send0 : ℕ → S0 → ProbComp (Option Msg × S0)
  /-- Incoming network-message step of sender `0`. -/
  recv0 : ℕ → Msg → S0 → ProbComp S0
  /-- Outgoing network-message step of receiver `1`. -/
  send1 : ℕ → S1 → ProbComp (Option Msg × S1)
  /-- Incoming network-message step of receiver `1`. -/
  recv1 : ℕ → Msg → S1 → ProbComp S1

/-- Unauthenticated point-to-point network queries for `PlainChannelProtocol`: the adversary may
pull outgoing messages from either party and deliver arbitrary messages to either party. -/
public inductive PlainChannelNetQ (Msg : Type) : Type
  | step0To1
  | deliverTo1 (msg : Msg)
  | step1To0
  | deliverTo0 (msg : Msg)
  deriving DecidableEq, Repr

/-- A single message-relay direction between sender `0` and receiver `1`. -/
public inductive ChannelRelayDir : Type
  | toRecv
  | toSender
  deriving DecidableEq, Repr

/-- Decode `AuthInput` into the shared channel operation (`some w` = `send w`, `none` = `recv`). -/
@[expose] public def authInputToOp : AuthInput → Option (List Bool)
  | .send w => some w
  | .recv => none

/-- Decode `SmtInput` into the shared channel operation (`some m` = `send m`, `none` = `recv`). -/
@[expose] public def smtInputToOp : SmtInput → Option (List Bool)
  | .send m => some m
  | .recv => none

/-- UC protocol wrapper for `P : PlainChannelProtocol S0 S1 Msg` at any party-input type `In`
decoded by `toOp`, with independent per-party initialization, empty initial network state, and
unmodified honest party local outputs. -/
@[expose] public def PlainChannelProtocol.toProtocolOf {In S0 S1 Msg : Type}
    (toOp : In → Option (List Bool)) (P : PlainChannelProtocol S0 S1 Msg) :
    Protocol 2 In (List Bool) (PlainChannelNetQ Msg) (Option Msg) :=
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
              let (o, s0') ← P.onInput0 κ (toOp x) st.1
              pure (o, (s0', st.2))
          else
            ProbOracleComp.sample do
              let (o, s1') ← P.onInput1 κ (toOp x) st.2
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

/-- UC protocol wrapper for `P` matching the `AuthInput` / `List Bool` interface of `fauth`. -/
@[expose] public def PlainChannelProtocol.toAuthProtocol {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) :
    Protocol 2 AuthInput (List Bool) (PlainChannelNetQ Msg) (Option Msg) :=
  P.toProtocolOf authInputToOp

/-- UC protocol wrapper for `P` matching the `SmtInput` / `List Bool` interface of `fsmt`. -/
@[expose] public def PlainChannelProtocol.toSmtProtocol {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) :
    Protocol 2 SmtInput (List Bool) (PlainChannelNetQ Msg) (Option Msg) :=
  P.toProtocolOf smtInputToOp

/-! ### Protocol call budgets -/

private theorem totalQB_sample {ι : Type} {I : ι → Type} {α : Type}
    {p : ProbComp α} {t : ℕ} (hp : p.IsQueryBounded t) :
    OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := I) p) t := by
  induction hp with
  | pure a n => exact OracleComp.IsCostBounded.pure a n
  | liftBind q cont n _ ih =>
    rw [ProbOracleComp.sample_bind, ProbOracleComp.sample, OracleComp.substitute_query]
    exact .liftBind (Sum.inl q) _ n ih

private theorem qb_sample_bind_pure {ι : Type} {I : ι → Type} {α β : Type}
    {p : ProbComp α} {f : α → β} {t : ℕ} (hp : p.IsQueryBounded t) :
    OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := I) (p >>= fun a => pure (f a))) t :=
  totalQB_sample <|
    (hp.bind fun a => OracleComp.IsCostBounded.pure (f a) 0).mono (by omega)

/-- Per-activation call budget for `PlainChannelProtocol.toProtocolOf` from pointwise `ProbComp`
call budgets on the initializer and transition samplers. -/
public theorem PlainChannelProtocol.toProtocolOf_isBounded {In S0 S1 Msg : Type}
    (toOp : In → Option (List Bool)) (P : PlainChannelProtocol S0 S1 Msg)
    (κ : ℕ) (C : Finset (Fin 2)) {t0 t1 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ x s, (P.onInput0 κ x s).IsQueryBounded tStep)
    (hIn1 : ∀ x s, (P.onInput1 κ x s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep) :
    (P.toProtocolOf toOp κ C).IsBounded (max (t0 + t1) tStep) := by
  refine ⟨?_, fun q st => ?_⟩
  · exact (h0.bind fun s0 =>
      h1.bind fun s1 => OracleComp.IsCostBounded.pure (s0, s1) 0).mono (by omega)
  · rcases q with ⟨i, x⟩ | nq
    · by_cases hi : i = 0
      · simp only [PlainChannelProtocol.toProtocolOf, hi, ↓reduceIte]
        exact (qb_sample_bind_pure (hIn0 (toOp x) st.1)).mono (le_max_right _ _)
      · simp only [PlainChannelProtocol.toProtocolOf, hi, ↓reduceIte]
        exact (qb_sample_bind_pure (hIn1 (toOp x) st.2)).mono (le_max_right _ _)
    · cases nq with
      | step0To1 => exact (qb_sample_bind_pure (hS0 st.1)).mono (le_max_right _ _)
      | deliverTo1 m => exact (qb_sample_bind_pure (hR1 m st.2)).mono (le_max_right _ _)
      | step1To0 => exact (qb_sample_bind_pure (hS1 st.2)).mono (le_max_right _ _)
      | deliverTo0 m => exact (qb_sample_bind_pure (hR0 m st.1)).mono (le_max_right _ _)

/-- Polynomial call budget for `PlainChannelProtocol.toProtocolOf` from polynomial `ProbComp` call
budgets on the initializer and transition samplers. -/
public theorem PlainChannelProtocol.toProtocolOf_polyBounded {In S0 S1 Msg : Type}
    (toOp : In → Option (List Bool)) (P : PlainChannelProtocol S0 S1 Msg)
    (p0 p1 pStep : Polynomial ℕ)
    (h0 : ∀ κ, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (h1 : ∀ κ, (P.init1 κ).IsQueryBounded (p1.eval κ))
    (hIn0 : ∀ κ x s, (P.onInput0 κ x s).IsQueryBounded (pStep.eval κ))
    (hIn1 : ∀ κ x s, (P.onInput1 κ x s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ κ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ κ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hS1 : ∀ κ s, (P.send1 κ s).IsQueryBounded (pStep.eval κ))
    (hR1 : ∀ κ m s, (P.recv1 κ m s).IsQueryBounded (pStep.eval κ)) :
    (P.toProtocolOf toOp).PolyBounded (p0 + p1 + pStep) := fun κ C =>
  (P.toProtocolOf_isBounded toOp κ C (h0 κ) (h1 κ) (hIn0 κ) (hIn1 κ)
    (hS0 κ) (hR0 κ) (hS1 κ) (hR1 κ)).mono <| by
      simp only [Polynomial.eval_add]
      omega

/-- Per-activation call budget for `PlainChannelProtocol.toAuthProtocol`. -/
public theorem PlainChannelProtocol.toAuthProtocol_isBounded {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) (κ : ℕ) (C : Finset (Fin 2)) {t0 t1 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ x s, (P.onInput0 κ x s).IsQueryBounded tStep)
    (hIn1 : ∀ x s, (P.onInput1 κ x s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep) :
    (P.toAuthProtocol κ C).IsBounded (max (t0 + t1) tStep) :=
  P.toProtocolOf_isBounded authInputToOp κ C h0 h1 hIn0 hIn1 hS0 hR0 hS1 hR1

/-- Polynomial call budget for `PlainChannelProtocol.toAuthProtocol`. -/
public theorem PlainChannelProtocol.toAuthProtocol_polyBounded {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) (p0 p1 pStep : Polynomial ℕ)
    (h0 : ∀ κ, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (h1 : ∀ κ, (P.init1 κ).IsQueryBounded (p1.eval κ))
    (hIn0 : ∀ κ x s, (P.onInput0 κ x s).IsQueryBounded (pStep.eval κ))
    (hIn1 : ∀ κ x s, (P.onInput1 κ x s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ κ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ κ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hS1 : ∀ κ s, (P.send1 κ s).IsQueryBounded (pStep.eval κ))
    (hR1 : ∀ κ m s, (P.recv1 κ m s).IsQueryBounded (pStep.eval κ)) :
    P.toAuthProtocol.PolyBounded (p0 + p1 + pStep) :=
  P.toProtocolOf_polyBounded authInputToOp p0 p1 pStep h0 h1 hIn0 hIn1 hS0 hR0 hS1 hR1

/-- Per-activation call budget for `PlainChannelProtocol.toSmtProtocol`. -/
public theorem PlainChannelProtocol.toSmtProtocol_isBounded {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) (κ : ℕ) (C : Finset (Fin 2)) {t0 t1 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ x s, (P.onInput0 κ x s).IsQueryBounded tStep)
    (hIn1 : ∀ x s, (P.onInput1 κ x s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep) :
    (P.toSmtProtocol κ C).IsBounded (max (t0 + t1) tStep) :=
  P.toProtocolOf_isBounded smtInputToOp κ C h0 h1 hIn0 hIn1 hS0 hR0 hS1 hR1

/-- Polynomial call budget for `PlainChannelProtocol.toSmtProtocol`. -/
public theorem PlainChannelProtocol.toSmtProtocol_polyBounded {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) (p0 p1 pStep : Polynomial ℕ)
    (h0 : ∀ κ, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (h1 : ∀ κ, (P.init1 κ).IsQueryBounded (p1.eval κ))
    (hIn0 : ∀ κ x s, (P.onInput0 κ x s).IsQueryBounded (pStep.eval κ))
    (hIn1 : ∀ κ x s, (P.onInput1 κ x s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ κ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ κ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hS1 : ∀ κ s, (P.send1 κ s).IsQueryBounded (pStep.eval κ))
    (hR1 : ∀ κ m s, (P.recv1 κ m s).IsQueryBounded (pStep.eval κ)) :
    P.toSmtProtocol.PolyBounded (p0 + p1 + pStep) :=
  P.toProtocolOf_polyBounded smtInputToOp p0 p1 pStep h0 h1 hIn0 hIn1 hS0 hR0 hS1 hR1

/-! ### Schedule runners, acceptance games, and distinguishing environments -/

/-- Execute `sched` directly on local sender and receiver states `(s0, s1)`. -/
@[expose] public def runDirectSched {S0 S1 Msg : Type} (P : PlainChannelProtocol S0 S1 Msg)
    (κ : ℕ) : List ChannelRelayDir → S0 → S1 → ProbComp (S0 × S1)
  | [], s0, s1 => pure (s0, s1)
  | .toRecv :: rest, s0, s1 => do
    let (m?, s0') ← P.send0 κ s0
    match m? with
    | some m =>
      let s1' ← P.recv1 κ m s1
      runDirectSched P κ rest s0' s1'
    | none => runDirectSched P κ rest s0' s1
  | .toSender :: rest, s0, s1 => do
    let (m?, s1') ← P.send1 κ s1
    match m? with
    | some m =>
      let s0' ← P.recv0 κ m s0
      runDirectSched P κ rest s0' s1'
    | none => runDirectSched P κ rest s0 s1'

/-- Honest execution output distribution: initialize sender `0` and receiver `1` independently, run
`preSched`, submit `some m` (`send m`) to sender `0`, run `postSched`, poll receiver `1` with
`none` (`recv`), and return receiver `1`'s raw `Option (List Bool)` output. -/
@[expose] public noncomputable def PlainChannelProtocol.acceptOutGame {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) (κ : ℕ) (preSched postSched : List ChannelRelayDir)
    (m : List Bool) : PMF (Option (List Bool)) :=
  ProbComp.eval do
    let s0 ← P.init0 κ
    let s1 ← P.init1 κ
    let (s0, s1) ← runDirectSched P κ preSched s0 s1
    let (_, s0) ← P.onInput0 κ (some m) s0
    let (_, s1) ← runDirectSched P κ postSched s0 s1
    let (out, _) ← P.onInput1 κ none s1
    pure out

/-- Honest execution acceptance game checking whether receiver `1` outputs `some m`. -/
@[expose] public noncomputable def PlainChannelProtocol.acceptGame {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) (κ : ℕ) (preSched postSched : List ChannelRelayDir)
    (m : List Bool) : Game :=
  (P.acceptOutGame κ preSched postSched m).map fun out => decide (out = some m)

/-- Probability that an honest execution of `P` on input `m` makes receiver `1` output
`some target`. -/
@[expose] public noncomputable def PlainChannelProtocol.recvProb {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) (κ : ℕ) (preSched postSched : List ChannelRelayDir)
    (m target : List Bool) : ℝ≥0 :=
  ((P.acceptOutGame κ preSched postSched m) (some target)).toNNReal

/-- Delivery probability of an honest execution of `P` along `(preSched, postSched)` on `m`. -/
@[expose] public noncomputable def PlainChannelProtocol.acceptProb {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) (κ : ℕ) (preSched postSched : List ChannelRelayDir)
    (m : List Bool) : ℝ≥0 :=
  Game.succProbability (P.acceptGame κ preSched postSched m)

/-- `acceptProb` equals the diagonal entry `recvProb m m`. -/
public theorem PlainChannelProtocol.acceptProb_eq_recvProb {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) (κ : ℕ) (preSched postSched : List ChannelRelayDir)
    (m : List Bool) :
    P.acceptProb κ preSched postSched m = P.recvProb κ preSched postSched m m := by
  rw [PlainChannelProtocol.acceptProb, PlainChannelProtocol.acceptGame,
    PlainChannelProtocol.recvProb, Game.succProbability, PMF.map_apply,
    tsum_eq_single (some m)]
  · simp
  · intro x hx
    simp [hx]

/-- For distinct messages `m0 != m1`, outputting `some m0` and outputting `some m1` are disjoint
events in `acceptOutGame`, so `acceptProb m0 + recvProb m0 m1 <= 1`. -/
public theorem acceptProb_add_recvProb_le_one {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg) (κ : ℕ) (preSched postSched : List ChannelRelayDir)
    {m0 m1 : List Bool} (hne : m0 ≠ m1) :
    P.acceptProb κ preSched postSched m0 + P.recvProb κ preSched postSched m0 m1 ≤ 1 := by
  let μ := P.acceptOutGame κ preSched postSched m0
  rw [P.acceptProb_eq_recvProb, PlainChannelProtocol.recvProb, PlainChannelProtocol.recvProb]
  have hsum : μ (some m0) + μ (some m1) ≤ 1 := by
    let f : Bool → Option (List Bool) := fun b => if b then some m0 else some m1
    have hinj : Function.Injective f := by
      intro a b hab
      cases a <;> cases b <;> simp_all [f]
    calc
      μ (some m0) + μ (some m1) = ∑ b : Bool, μ (f b) := by simp [f]
      _ = ∑' b : Bool, μ (f b) := (tsum_fintype _).symm
      _ ≤ ∑' x, μ x := tsum_comp_le_tsum_of_injective hinj μ
      _ = 1 := μ.tsum_coe
  exact_mod_cast (show ((μ (some m0)).toNNReal : ℝ≥0∞) + (μ (some m1)).toNNReal ≤ 1 by
    rw [ENNReal.coe_toNNReal (μ.apply_ne_top _), ENNReal.coe_toNNReal (μ.apply_ne_top _)]
    exact hsum)

/-- Passively relay `sched` between honest parties `0` and `1` through the dummy adversary. -/
@[expose] public def runHonestSched (In Msg : Type) :
    List ChannelRelayDir →
      ProbOracleComp (execSpec 2 In (List Bool) (RoutedNetQ 2 In (PlainChannelNetQ Msg))
        (RoutedNetR (List Bool) (Option Msg))) Unit
  | [] => pure ()
  | .toRecv :: rest => do
    let r ← queryAdv (.inr .step0To1)
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliverTo1 m))
      runHonestSched In Msg rest
    | _ => runHonestSched In Msg rest
  | .toSender :: rest => do
    let r ← queryAdv (.inr .step1To0)
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliverTo0 m))
      runHonestSched In Msg rest
    | _ => runHonestSched In Msg rest

/-- Replay `sched` from a locally simulated sender state `s0` against receiver `1` via the
unauthenticated network queries `step1To0` and `deliverTo1` (never contacting party `0`). -/
@[expose] public def runForgeSched {In S0 S1 Msg : Type} (P : PlainChannelProtocol S0 S1 Msg)
    (κ : ℕ) : List ChannelRelayDir → S0 →
      ProbOracleComp (execSpec 2 In (List Bool) (RoutedNetQ 2 In (PlainChannelNetQ Msg))
        (RoutedNetR (List Bool) (Option Msg))) S0
  | [], s0 => pure s0
  | .toRecv :: rest, s0 => do
    let (m?, s0') ← ProbOracleComp.sample (P.send0 κ s0)
    match m? with
    | some m =>
      let _ ← queryAdv (.inr (.deliverTo1 m))
      runForgeSched P κ rest s0'
    | none => runForgeSched P κ rest s0'
  | .toSender :: rest, s0 => do
    let r ← queryAdv (.inr .step1To0)
    match r with
    | .inr (some m) =>
      let s0' ← ProbOracleComp.sample (P.recv0 κ m s0)
      runForgeSched P κ rest s0'
    | _ => runForgeSched P κ rest s0

/-- Replay `sched` from a locally simulated receiver state `s1` against sender `0` via the
unauthenticated network queries `step0To1` and `deliverTo0` (never contacting party `1`). -/
@[expose] public def runExtractSched {In S0 S1 Msg : Type} (P : PlainChannelProtocol S0 S1 Msg)
    (κ : ℕ) : List ChannelRelayDir → S1 →
      ProbOracleComp (execSpec 2 In (List Bool) (RoutedNetQ 2 In (PlainChannelNetQ Msg))
        (RoutedNetR (List Bool) (Option Msg))) S1
  | [], s1 => pure s1
  | .toRecv :: rest, s1 => do
    let r ← queryAdv (.inr .step0To1)
    match r with
    | .inr (some m) =>
      let s1' ← ProbOracleComp.sample (P.recv1 κ m s1)
      runExtractSched P κ rest s1'
    | _ => runExtractSched P κ rest s1
  | .toSender :: rest, s1 => do
    let (m?, s1') ← ProbOracleComp.sample (P.send1 κ s1)
    match m? with
    | some m =>
      let _ ← queryAdv (.inr (.deliverTo0 m))
      runExtractSched P κ rest s1'
    | none => runExtractSched P κ rest s1'

/-- Honest passive-relay environment at `C = empty`: relays `preSched`, inputs `send (msg kappa)` to
party `0`, relays `postSched`, polls party `1` with `recv`, and checks for `some (msg kappa)`. -/
@[expose] public def honestEnv {In : Type} (send : List Bool → In) (recv : In) (Msg : Type)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool) :
    Environment 2 In (List Bool)
      (RoutedNetQ 2 In (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)) :=
  fun κ _ => do
    runHonestSched In Msg (preSched κ)
    let _ ← queryParty 0 (send (msg κ))
    runHonestSched In Msg (postSched κ)
    let out ← queryParty 1 recv
    pure (decide (out = some (msg κ)))

/-- Active sender-impersonation environment at `C = empty`: never activates party `0`, runs a local
copy of sender `0` through `preSched`, `send (msg kappa)`, and `postSched` against honest receiver
`1` via the unauthenticated network, polls party `1` with `recv`, and checks for
`some (msg kappa)`. -/
@[expose] public def forgeEnv {In S0 S1 Msg : Type} (recv : In)
    (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool) :
    Environment 2 In (List Bool)
      (RoutedNetQ 2 In (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)) :=
  fun κ _ => do
    let s0 ← ProbOracleComp.sample (P.init0 κ)
    let s0 ← runForgeSched P κ (preSched κ) s0
    let (_, s0) ← ProbOracleComp.sample (P.onInput0 κ (some (msg κ)) s0)
    let _ ← runForgeSched P κ (postSched κ) s0
    let out ← queryParty 1 recv
    pure (decide (out = some (msg κ)))

/-- Active two-session MITM message-substitution environment at `C = empty`: runs real sender `0`
(on `m0 kappa`) against a local receiver `1'` along `(pre0, post0)` and a local sender `0'` (on
`m1 kappa`) against real receiver `1` along `(pre1, post1)`, checking that `1'` receives
`some (m0 kappa)` while `1` receives `some (m1 kappa)`. -/
@[expose] public def mitmSubstEnv {In S0 S1 Msg : Type} (send : List Bool → In) (recv : In)
    (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool) :
    Environment 2 In (List Bool)
      (RoutedNetQ 2 In (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)) :=
  fun κ _ => do
    let s1' ← ProbOracleComp.sample (P.init1 κ)
    let s1' ← runExtractSched P κ (pre0 κ) s1'
    let _ ← queryParty 0 (send (m0 κ))
    let s1' ← runExtractSched P κ (post0 κ) s1'
    let (out1', _) ← ProbOracleComp.sample (P.onInput1 κ none s1')
    let s0' ← ProbOracleComp.sample (P.init0 κ)
    let s0' ← runForgeSched P κ (pre1 κ) s0'
    let (_, s0') ← ProbOracleComp.sample (P.onInput0 κ (some (m1 κ)) s0')
    let _ ← runForgeSched P κ (post1 κ) s0'
    let out1 ← queryParty 1 recv
    pure (decide (out1' = some (m0 κ) ∧ out1 = some (m1 κ)))

/-- Active MITM confidentiality-extraction environment at `C = empty` for `fsmt`: flips a fair bit
`b`, runs real sender `0` (on `m0 kappa` if `b` else `m1 kappa`) against a local receiver `1'`
along `(preSched, postSched)` without activating party `1`, and guesses whether `b = true` by
testing `out1' = some (m0 kappa)`. -/
@[expose] public noncomputable def extractSmtEnv {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool) :
    Environment 2 SmtInput (List Bool)
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)) :=
  fun κ _ => do
    let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
    let s1' ← ProbOracleComp.sample (P.init1 κ)
    let s1' ← runExtractSched P κ (preSched κ) s1'
    let _ ← queryParty 0 (.send (if b then m0 κ else m1 κ))
    let s1' ← runExtractSched P κ (postSched κ) s1'
    let (out1', _) ← ProbOracleComp.sample (P.onInput1 κ none s1')
    pure (if b then decide (out1' = some (m0 κ)) else decide (out1' ≠ some (m0 κ)))

/-! ### External and total query budgets -/

private theorem extQB_runHonestSched (In Msg : Type) (sched : List ChannelRelayDir) :
    ProbOracleComp.IsQueryBounded (runHonestSched In Msg sched) (2 * sched.length) := by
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

private theorem extQB_runForgeSched {In S0 S1 Msg : Type} (P : PlainChannelProtocol S0 S1 Msg)
    (κ : ℕ) (sched : List ChannelRelayDir) (s0 : S0) :
    ProbOracleComp.IsQueryBounded (runForgeSched (In := In) P κ sched s0) sched.length := by
  induction sched generalizing s0 with
  | nil => exact OracleComp.IsCostBounded.pure s0 0
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      dsimp only [runForgeSched, List.length_cons]
      refine ProbOracleComp.isCostBounded_sample_bind fun ⟨m?, s0'⟩ => ?_
      cases m? with
      | none => exact (ih s0').mono (by omega)
      | some _ =>
        exact ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun _ => ih s0'
    | toSender =>
      dsimp only [runForgeSched, List.length_cons]
      refine ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih s0
      · exact ih s0
      · exact ProbOracleComp.isCostBounded_sample_bind fun s0' => ih s0'

private theorem extQB_runExtractSched {In S0 S1 Msg : Type} (P : PlainChannelProtocol S0 S1 Msg)
    (κ : ℕ) (sched : List ChannelRelayDir) (s1 : S1) :
    ProbOracleComp.IsQueryBounded (runExtractSched (In := In) P κ sched s1) sched.length := by
  induction sched generalizing s1 with
  | nil => exact OracleComp.IsCostBounded.pure s1 0
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      dsimp only [runExtractSched, List.length_cons]
      refine ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih s1
      · exact ih s1
      · exact ProbOracleComp.isCostBounded_sample_bind fun s1' => ih s1'
    | toSender =>
      dsimp only [runExtractSched, List.length_cons]
      refine ProbOracleComp.isCostBounded_sample_bind fun ⟨m?, s1'⟩ => ?_
      cases m? with
      | none => exact (ih s1').mono (by omega)
      | some _ =>
        exact ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun _ => ih s1'

private theorem totalQB_runForgeSched {In S0 S1 Msg : Type} (P : PlainChannelProtocol S0 S1 Msg)
    (κ : ℕ) {tStep : ℕ}
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (sched : List ChannelRelayDir) (s0 : S0) :
    OracleComp.IsQueryBounded (runForgeSched (In := In) P κ sched s0)
      (sched.length * (tStep + 1)) := by
  induction sched generalizing s0 with
  | nil => exact (OracleComp.IsCostBounded.pure s0 0).mono (by simp)
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      dsimp only [runForgeSched, List.length_cons]
      have hs := totalQB_sample
        (I := execSpec 2 In (List Bool) (RoutedNetQ 2 In (PlainChannelNetQ Msg))
          (RoutedNetR (List Bool) (Option Msg))) (hS0 s0)
      have hcont : ∀ p : Option Msg × S0,
          OracleComp.IsQueryBounded
            (match p.1 with
              | some m => do
                let _ ← queryAdv (n := 2) (In := In) (Out := List Bool)
                  (AdvQ := RoutedNetQ 2 In (PlainChannelNetQ Msg))
                  (AdvR := RoutedNetR (List Bool) (Option Msg))
                  (.inr (.deliverTo1 m))
                runForgeSched (In := In) P κ rest p.2
              | none => runForgeSched (In := In) P κ rest p.2)
            (1 + rest.length * (tStep + 1)) := by
        rintro ⟨_ | m, s0'⟩
        · exact (ih s0').mono (by omega)
        · have hq : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := In) (Out := List Bool)
              (AdvQ := RoutedNetQ 2 In (PlainChannelNetQ Msg))
              (AdvR := RoutedNetR (List Bool) (Option Msg)) (.inr (.deliverTo1 m))) 1 :=
            OracleComp.IsCostBounded.query (cost := fun _ => 1) _
          exact (hq.bind fun _ => ih s0').mono (by omega)
      exact (hs.bind hcont).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)
    | toSender =>
      dsimp only [runForgeSched, List.length_cons]
      have hq : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := In) (Out := List Bool)
          (AdvQ := RoutedNetQ 2 In (PlainChannelNetQ Msg))
          (AdvR := RoutedNetR (List Bool) (Option Msg)) (.inr .step1To0)) 1 :=
        OracleComp.IsCostBounded.query (cost := fun _ => 1) _
      have hcont : ∀ r : RoutedNetR (List Bool) (Option Msg),
          OracleComp.IsQueryBounded
            (match r with
              | .inr (some m) => do
                let s0' ← ProbOracleComp.sample (P.recv0 κ m s0)
                runForgeSched (In := In) P κ rest s0'
              | _ => runForgeSched (In := In) P κ rest s0)
            (tStep + rest.length * (tStep + 1)) := by
        rintro (_ | (_ | m))
        · exact (ih s0).mono (by omega)
        · exact (ih s0).mono (by omega)
        · exact ((totalQB_sample (hR0 m s0)).bind fun s0' => ih s0').mono (by omega)
      exact (hq.bind hcont).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)

private theorem totalQB_runExtractSched {In S0 S1 Msg : Type} (P : PlainChannelProtocol S0 S1 Msg)
    (κ : ℕ) {tStep : ℕ}
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep)
    (sched : List ChannelRelayDir) (s1 : S1) :
    OracleComp.IsQueryBounded (runExtractSched (In := In) P κ sched s1)
      (sched.length * (tStep + 1)) := by
  induction sched generalizing s1 with
  | nil => exact (OracleComp.IsCostBounded.pure s1 0).mono (by simp)
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      dsimp only [runExtractSched, List.length_cons]
      have hq : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := In) (Out := List Bool)
          (AdvQ := RoutedNetQ 2 In (PlainChannelNetQ Msg))
          (AdvR := RoutedNetR (List Bool) (Option Msg)) (.inr .step0To1)) 1 :=
        OracleComp.IsCostBounded.query (cost := fun _ => 1) _
      have hcont : ∀ r : RoutedNetR (List Bool) (Option Msg),
          OracleComp.IsQueryBounded
            (match r with
              | .inr (some m) => do
                let s1' ← ProbOracleComp.sample (P.recv1 κ m s1)
                runExtractSched (In := In) P κ rest s1'
              | _ => runExtractSched (In := In) P κ rest s1)
            (tStep + rest.length * (tStep + 1)) := by
        rintro (_ | (_ | m))
        · exact (ih s1).mono (by omega)
        · exact (ih s1).mono (by omega)
        · exact ((totalQB_sample (hR1 m s1)).bind fun s1' => ih s1').mono (by omega)
      exact (hq.bind hcont).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)
    | toSender =>
      dsimp only [runExtractSched, List.length_cons]
      have hs := totalQB_sample
        (I := execSpec 2 In (List Bool) (RoutedNetQ 2 In (PlainChannelNetQ Msg))
          (RoutedNetR (List Bool) (Option Msg))) (hS1 s1)
      have hcont : ∀ p : Option Msg × S1,
          OracleComp.IsQueryBounded
            (match p.1 with
              | some m => do
                let _ ← queryAdv (n := 2) (In := In) (Out := List Bool)
                  (AdvQ := RoutedNetQ 2 In (PlainChannelNetQ Msg))
                  (AdvR := RoutedNetR (List Bool) (Option Msg))
                  (.inr (.deliverTo0 m))
                runExtractSched (In := In) P κ rest p.2
              | none => runExtractSched (In := In) P κ rest p.2)
            (1 + rest.length * (tStep + 1)) := by
        rintro ⟨_ | m, s1'⟩
        · exact (ih s1').mono (by omega)
        · have hq : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := In) (Out := List Bool)
              (AdvQ := RoutedNetQ 2 In (PlainChannelNetQ Msg))
              (AdvR := RoutedNetR (List Bool) (Option Msg)) (.inr (.deliverTo0 m))) 1 :=
            OracleComp.IsCostBounded.query (cost := fun _ => 1) _
          exact (hq.bind fun _ => ih s1').mono (by omega)
      exact (hs.bind hcont).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)

/-- External query budget `2 * (preSched kappa).length + 2 * (postSched kappa).length + 2` for
`honestEnv`. -/
public theorem isExtQueryBounded_honestEnv {In : Type} (send : List Bool → In) (recv : In)
    (Msg : Type) (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (honestEnv send recv Msg preSched postSched msg κ z)
      (2 * (preSched κ).length + 2 * (postSched κ).length + 2) := by
  dsimp only [honestEnv]
  refine ((extQB_runHonestSched In Msg (preSched κ)).bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 2 * (postSched κ).length + 1) fun _ =>
      (extQB_runHonestSched In Msg (postSched κ)).bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- External query budget `(preSched kappa).length + (postSched kappa).length + 1` for `forgeEnv`
(independent of `P`'s internal coin counts). -/
public theorem isExtQueryBounded_forgeEnv {In S0 S1 Msg : Type} (recv : In)
    (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (forgeEnv recv P preSched postSched msg κ z)
      ((preSched κ).length + (postSched κ).length + 1) := by
  dsimp only [forgeEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun s0 => ?_
  refine ((extQB_runForgeSched P κ (preSched κ) s0).bind fun s0' =>
    ProbOracleComp.isCostBounded_sample_bind fun ⟨_, s0''⟩ =>
      (extQB_runForgeSched P κ (postSched κ) s0'').bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- External query budget `|pre0| + |post0| + |pre1| + |post1| + 2` for `mitmSubstEnv`
(independent of `P`'s internal coin counts). -/
public theorem isExtQueryBounded_mitmSubstEnv {In S0 S1 Msg : Type}
    (send : List Bool → In) (recv : In) (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (mitmSubstEnv send recv P pre0 post0 pre1 post1 m0 m1 κ z)
      ((pre0 κ).length + (post0 κ).length + (pre1 κ).length + (post1 κ).length + 2) := by
  dsimp only [mitmSubstEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun s1' =>
    ((extQB_runExtractSched P κ (pre0 κ) s1').bind fun s1'' =>
      ProbOracleComp.isCostBounded_query_bind
        (n := (post0 κ).length + (pre1 κ).length + (post1 κ).length + 1) fun _ =>
        ((extQB_runExtractSched P κ (post0 κ) s1'').bind fun s1''' =>
          ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun s0' =>
              (extQB_runForgeSched P κ (pre1 κ) s0').bind fun s0'' =>
                ProbOracleComp.isCostBounded_sample_bind fun (p : Option (List Bool) × S0) =>
                  (extQB_runForgeSched P κ (post1 κ) p.2).bind fun _ =>
                    ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
                      OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono (by omega)

/-- External query budget `(preSched kappa).length + (postSched kappa).length + 1` for
`extractSmtEnv` (independent of `P`'s internal coin counts). -/
public theorem isExtQueryBounded_extractSmtEnv {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (extractSmtEnv P preSched postSched m0 m1 κ z)
      ((preSched κ).length + (postSched κ).length + 1) := by
  dsimp only [extractSmtEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun s1' =>
      ((extQB_runExtractSched P κ (preSched κ) s1').bind fun s1'' =>
        ProbOracleComp.isCostBounded_query_bind (n := (postSched κ).length) fun _ =>
          (extQB_runExtractSched P κ (postSched κ) s1'').bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Total call budget (private samples plus external queries) for `forgeEnv`. -/
public theorem isQueryBounded_forgeEnv {In S0 S1 Msg : Type} (recv : In)
    (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) {t0 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0)
    (hIn0 : ∀ x s, (P.onInput0 κ x s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (forgeEnv recv P preSched postSched msg κ z)
      (t0 + ((preSched κ).length + (postSched κ).length + 1) * (tStep + 1)) := by
  dsimp only [forgeEnv]
  refine ((totalQB_sample h0).bind fun s0 =>
    (totalQB_runForgeSched P κ hS0 hR0 (preSched κ) s0).bind fun s0' =>
      (totalQB_sample (hIn0 (some (msg κ)) s0')).bind fun ⟨_, s0''⟩ =>
        (totalQB_runForgeSched P κ hS0 hR0 (postSched κ) s0'').bind fun _ =>
          (OracleComp.IsCostBounded.query (cost := fun _ => 1)
            (Sum.inr (Sum.inl ((1 : Fin 2), recv)))).bind
            fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by
    simp only [Nat.add_mul, Nat.one_mul]
    omega)

/-- Total call budget (private samples plus external queries) for `mitmSubstEnv`. -/
public theorem isQueryBounded_mitmSubstEnv {In S0 S1 Msg : Type}
    (send : List Bool → In) (recv : In) (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) {t0 t1 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ x s, (P.onInput0 κ x s).IsQueryBounded tStep)
    (hIn1 : ∀ x s, (P.onInput1 κ x s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (mitmSubstEnv send recv P pre0 post0 pre1 post1 m0 m1 κ z)
      (t0 + t1 + ((pre0 κ).length + (post0 κ).length + (pre1 κ).length + (post1 κ).length + 2) *
        (tStep + 1)) := by
  dsimp only [mitmSubstEnv]
  refine ((totalQB_sample h1).bind fun s1' =>
    (totalQB_runExtractSched P κ hS1 hR1 (pre0 κ) s1').bind fun s1'' =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (Sum.inr (Sum.inl ((0 : Fin 2), send (m0 κ))))).bind fun _ =>
        (totalQB_runExtractSched P κ hS1 hR1 (post0 κ) s1'').bind fun s1''' =>
          (totalQB_sample (hIn1 none s1''')).bind fun _ =>
            (totalQB_sample h0).bind fun s0' =>
              (totalQB_runForgeSched P κ hS0 hR0 (pre1 κ) s0').bind fun s0'' =>
                (totalQB_sample (hIn0 (some (m1 κ)) s0'')).bind fun ⟨_, s0'''⟩ =>
                  (totalQB_runForgeSched P κ hS0 hR0 (post1 κ) s0''').bind fun _ =>
                    (OracleComp.IsCostBounded.query (cost := fun _ => 1)
                      (Sum.inr (Sum.inl ((1 : Fin 2), recv)))).bind
                      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by
    simp only [Nat.add_mul]
    omega)

/-- Total call budget (private samples plus external queries) for `extractSmtEnv`. -/
public theorem isQueryBounded_extractSmtEnv {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) {t1 tStep : ℕ}
    (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn1 : ∀ x s, (P.onInput1 κ x s).IsQueryBounded tStep)
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (extractSmtEnv P preSched postSched m0 m1 κ z)
      (1 + t1 + ((preSched κ).length + (postSched κ).length + 1) * (tStep + 1)) := by
  dsimp only [extractSmtEnv]
  refine ((totalQB_sample (ProbComp.isQueryBounded_uniform Bool)).bind fun b =>
    (totalQB_sample h1).bind fun s1' =>
      (totalQB_runExtractSched P κ hS1 hR1 (preSched κ) s1').bind fun s1'' =>
        (OracleComp.IsCostBounded.query (cost := fun _ => 1)
          (Sum.inr (Sum.inl ((0 : Fin 2), SmtInput.send (if b then m0 κ else m1 κ))))).bind
          fun _ =>
          (totalQB_runExtractSched P κ hS1 hR1 (postSched κ) s1'').bind fun s1''' =>
            (totalQB_sample (hIn1 none s1''')).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by
    simp only [Nat.add_mul, Nat.one_mul]
    omega)

end Cslib.Crypto.Protocols.UC.ChannelImpossibility
