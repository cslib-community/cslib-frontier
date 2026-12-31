/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DistributedProtocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Sender-Tagged Network, Schedules, and Witnesses for `fanon` Impossibility

This module provides the plain-model protocol interface (`PlainAnonProtocol`), single-active-client
multi-round execution schedules (`AnonSchedStep`, `deliverCheckEnv`, `senderEmitEnv`), query-budget
lemmas, single-step routing unfoldings, and the concrete non-vacuity witness
`directPlainAnonProtocol` used by
`CslibFrontier/Crypto/Protocols/UC/Impossibility/AnonymousChannel.lean` and
`CslibFrontier/Crypto/Protocols/UC/Impossibility/AnonymousChannel/TypedPush.lean`.

All definitions and results are original library infrastructure (no cited theorem and no
computational hardness assumption).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PlainAnonNetQ`, `Cslib.Crypto.Protocols.UC.PlainAnonNetR`,
  `Cslib.Crypto.Protocols.UC.PlainAnonNetState`,
  `Cslib.Crypto.Protocols.UC.PlainAnonNetState.empty`,
  `Cslib.Crypto.Protocols.UC.plainAnonNetStep`: sender-tagged point-to-point network state and
  transitions.
* `Cslib.Crypto.Protocols.UC.PlainAnonStepOut`, `Cslib.Crypto.Protocols.UC.PlainAnonProtocol`,
  `Cslib.Crypto.Protocols.UC.PlainAnonProtocol.toDistributed`,
  `Cslib.Crypto.Protocols.UC.PlainAnonProtocol.toProtocol`,
  `Cslib.Crypto.Protocols.UC.PlainAnonSim`: plain-model anonymous-channel protocol class and
  compiler to `UC.Protocol`.
* `Cslib.Crypto.Protocols.UC.AnonSchedStep`, `Cslib.Crypto.Protocols.UC.AnonSchedStep.Valid`,
  `Cslib.Crypto.Protocols.UC.runAnonSched`, `Cslib.Crypto.Protocols.UC.isReqPayload`,
  `Cslib.Crypto.Protocols.UC.deliverCheckEnv`, `Cslib.Crypto.Protocols.UC.senderEmitEnv`,
  `Cslib.Crypto.Protocols.UC.PlainAnonProtocol.deliverProb`,
  `Cslib.Crypto.Protocols.UC.PlainAnonProtocol.emitProb`: schedules, environments, and
  completeness / emission probabilities.
* `Cslib.Crypto.Protocols.UC.directPlainAnonProtocol`: minimal perfectly complete plain-model
  forwarding protocol witnessing non-vacuity.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_senderEmitEnv`,
  `Cslib.Crypto.Protocols.UC.senderEmitEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_permuteEnv`: exact `sched.length + 2` query budgets.
* `Cslib.Crypto.Protocols.UC.directPlainAnonProtocol_deliverProb_eq_one`,
  `Cslib.Crypto.Protocols.UC.directPlainAnonProtocol_emitProb_eq_one`: exact completeness `1` and
  emission `1` certificates for `directPlainAnonProtocol`.

## Interface lemmas

`plainAnon_handle_party`, `plainAnon_handle_net`, `plainAnon_outbox_preserve_party`,
`plainAnon_outbox_preserve_net`, `plainAnon_closeEval_net`,
`plainAnon_outbox_empty_after_permuted_sched`, `exec_real_senderEmitEnv_aux_indep`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open OracleComp (sumHandler)
open scoped NNReal

/-! ### Plain-model sender-tagged point-to-point network and protocol class -/

/-- Network queries on a sender-tagged point-to-point network for `n + 1` parties: passively
inspect party `src`'s sender-tagged outbox, deliver its `idx`-th packet to its destination inbox,
or inject an arbitrary message to `dst`. -/
inductive PlainAnonNetQ (n : ℕ) (Msg : Type) : Type
  | readOutbox (src : Fin (n + 1))
  | deliver (src : Fin (n + 1)) (idx : ℕ)
  | inject (dst : Fin (n + 1)) (msg : Msg)
  deriving DecidableEq, Repr

/-- Network replies on a sender-tagged point-to-point network for `n + 1` parties. -/
inductive PlainAnonNetR (n : ℕ) (Msg : Type) : Type
  | outbox (pkts : List (Fin (n + 1) × Msg))
  | ack
  deriving DecidableEq, Repr

/-- Shared state of a sender-tagged point-to-point network: per-party delivered inbox and
append-only sender-tagged outbox. -/
@[ext] structure PlainAnonNetState (n : ℕ) (Msg : Type) : Type where
  /-- Messages delivered to party `i` since its previous activation. -/
  inbox : Fin (n + 1) → List Msg
  /-- Append-only list of `(dst, msg)` packets emitted by party `i`. -/
  outbox : Fin (n + 1) → List (Fin (n + 1) × Msg)

/-- Empty initial plain-network state (no trusted mix or pre-populated anonymous buffer). -/
@[expose] def PlainAnonNetState.empty {n : ℕ} {Msg : Type} : PlainAnonNetState n Msg where
  inbox _ := []
  outbox _ := []

/-- Deterministic transition of the sender-tagged network on query `q`. -/
@[expose] def plainAnonNetStep {n : ℕ} {Msg : Type} (q : PlainAnonNetQ n Msg)
    (ns : PlainAnonNetState n Msg) : PlainAnonNetR n Msg × PlainAnonNetState n Msg :=
  match q with
  | .readOutbox src => (.outbox (ns.outbox src), ns)
  | .deliver src idx =>
    match (ns.outbox src)[idx]? with
    | some (dst, msg) =>
      (.ack, { ns with inbox := Function.update ns.inbox dst (ns.inbox dst ++ [msg]) })
    | none => (.ack, ns)
  | .inject dst msg =>
    (.ack, { ns with inbox := Function.update ns.inbox dst (ns.inbox dst ++ [msg]) })

/-- Single-activation output of a party in a `PlainAnonProtocol`: updated local state, outgoing
packets addressed to destinations, and optional party output. -/
structure PlainAnonStepOut (n : ℕ) (PartyState Msg : Type) : Type where
  /-- Updated local state of the activated party. -/
  state : PartyState
  /-- Outgoing `(dst, msg)` packets appended to the party's sender-tagged outbox. -/
  sent : List (Fin (n + 1) × Msg)
  /-- Optional output returned on the party port. -/
  out : Option AnonOutput

/-- An `(n + 1)`-party plain-model anonymous-channel protocol over a sender-tagged point-to-point
network with independently initialized local states and no trusted mix/setup. -/
structure PlainAnonProtocol (n : ℕ) (Msg : Type) : Type 1 where
  /-- Local state type of each individual party. -/
  PartyState : Type
  /-- Independent per-party initial state sampler at security parameter `kappa`. -/
  initParty : ℕ → Fin (n + 1) → ProbComp PartyState
  /-- Per-party randomized step reading only `(i, x, localState, inbox i)`. -/
  step : ℕ → Fin (n + 1) → AnonInput → PartyState → List Msg →
    ProbComp (PlainAnonStepOut n PartyState Msg)

/-- Compile a `PlainAnonProtocol` into a `DistributedProtocol` with isolated per-party states and
sender-tagged point-to-point network state `PlainAnonNetState`. -/
@[expose] def PlainAnonProtocol.toDistributed {n : ℕ} {Msg : Type}
    (P : PlainAnonProtocol n Msg) :
    DistributedProtocol (n + 1) AnonInput AnonOutput
      (PlainAnonNetQ n Msg) (PlainAnonNetR n Msg) where
  PartyState := P.PartyState
  NetState := PlainAnonNetState n Msg
  initParty := P.initParty
  initNet _ := pure PlainAnonNetState.empty
  onInput κ i x := fun (ps, ns) => do
    let res ← P.step κ i x ps (ns.inbox i)
    return (res.out,
      (res.state,
        { inbox := Function.update ns.inbox i []
          outbox := Function.update ns.outbox i (ns.outbox i ++ res.sent) }))
  onNet _ q := fun ns => pure (plainAnonNetStep q ns)

/-- Static-corruption UC `Protocol` compiled from a `PlainAnonProtocol`. -/
@[expose] def PlainAnonProtocol.toProtocol {n : ℕ} {Msg : Type}
    (P : PlainAnonProtocol n Msg) :
    Protocol (n + 1) AnonInput AnonOutput (PlainAnonNetQ n Msg) (PlainAnonNetR n Msg) :=
  P.toDistributed.toProtocol

/-- Simulator for `fanon` facing the dummy adversary interface of a `PlainAnonProtocol`. -/
abbrev PlainAnonSim (n : ℕ) (Msg : Type) : Type 1 :=
  ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR
    (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
    (RoutedNetR AnonOutput (PlainAnonNetR n Msg))

/-! ### Multi-round single-active-client schedules and environments -/

/-- One step of a single-active-client multi-round schedule between a designated client `c`,
issuer `0`, and optional other parties `j` (never activating the swapped peer `c2`). -/
inductive AnonSchedStep (n : ℕ) : Type
  | clientInput (x : AnonInput)
  | otherInput (j : Fin (n + 1)) (x : AnonInput)
  | deliverClient (idx : ℕ)
  | deliverOther (src : Fin (n + 1)) (idx : ℕ)
  deriving DecidableEq, Repr

/-- Validity of a schedule step for distinct clients `(c1, c2)`: non-client steps (`otherInput`,
`deliverOther`) avoid `c1`, and `otherInput` also avoids `c2` so swapping `c1 <-> c2` never
activates `c1`. -/
@[expose] def AnonSchedStep.Valid {n : ℕ} (c₁ c₂ : Fin (n + 1)) : AnonSchedStep n → Prop
  | .clientInput _ => True
  | .otherInput j _ => j ≠ c₁ ∧ j ≠ c₂
  | .deliverClient _ => True
  | .deliverOther src _ => src ≠ c₁

/-- Execute a multi-round schedule `sched` for designated client `c` against the dummy-adversary
interface of a plain-model anonymous-channel protocol. -/
@[expose] def runAnonSched {n : ℕ} {Msg : Type} (c : Fin (n + 1)) :
    List (AnonSchedStep n) →
    ProbOracleComp
      (execSpec (n + 1) AnonInput AnonOutput
        (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
        (RoutedNetR AnonOutput (PlainAnonNetR n Msg))) PUnit
  | [] => pure PUnit.unit
  | .clientInput x :: rest => do
    let _ ← queryParty c x
    runAnonSched c rest
  | .otherInput j x :: rest => do
    let _ ← queryParty j x
    runAnonSched c rest
  | .deliverClient idx :: rest => do
    let _ ← queryAdv (.inr (.deliver c idx))
    runAnonSched c rest
  | .deliverOther src idx :: rest => do
    let _ ← queryAdv (.inr (.deliver src idx))
    runAnonSched c rest

/-- Test whether an issuer output delivers a request carrying payload `m`. -/
@[expose] def isReqPayload (m : List Bool) : Option AnonOutput → Bool
  | some (.req _ p) => decide (p = m)
  | _ => false

/-- Honest single-active-client delivery-completeness environment: client `c` submits `.sendReq m`,
runs `sched`, and issuer `0` polls `.pollReq`; returns `true` iff issuer `0` outputs
`some (.req h m)`. -/
@[expose] def deliverCheckEnv {n : ℕ} {Msg : Type} (sched : List (AnonSchedStep n))
    (c : Fin (n + 1)) (m : List Bool) :
    Environment (n + 1) AnonInput AnonOutput
      (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
      (RoutedNetR AnonOutput (PlainAnonNetR n Msg)) :=
  fun _ _ => do
    let _ ← queryParty c (.sendReq m)
    runAnonSched c sched
    let out ← queryParty 0 .pollReq
    return isReqPayload m out

/-- Passive traffic-analysis environment: client `c` submits `.sendReq m`, runs `sched`, and reads
client `c`'s sender-tagged outbox via `dummyAdversary`; returns `true` iff `outbox c` is nonempty.
-/
@[expose] def senderEmitEnv {n : ℕ} {Msg : Type} (sched : List (AnonSchedStep n))
    (c : Fin (n + 1)) (m : List Bool) :
    Environment (n + 1) AnonInput AnonOutput
      (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
      (RoutedNetR AnonOutput (PlainAnonNetR n Msg)) :=
  fun _ _ => do
    let _ ← queryParty c (.sendReq m)
    runAnonSched c sched
    match ← queryAdv (.inr (.readOutbox c)) with
    | .inr (.outbox pkts) => return !pkts.isEmpty
    | _ => return false

/-- Single-active-client delivery completeness probability of `P` on client `c` and payload `m`
under schedule `sched`, corruption set `C`, and security parameter `kappa`. -/
@[expose] noncomputable def PlainAnonProtocol.deliverProb {n : ℕ} {Msg : Type}
    (P : PlainAnonProtocol n Msg) (sched : List (AnonSchedStep n))
    (C : Finset (Fin (n + 1))) (κ : ℕ) (c : Fin (n + 1)) (m : List Bool) : ℝ≥0 :=
  Game.succProbability
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) C (deliverCheckEnv sched c m) κ []).eval

/-- Packet-emission probability of `P` on client `c` and payload `m` under schedule `sched`,
corruption set `C`, and security parameter `kappa`. -/
@[expose] noncomputable def PlainAnonProtocol.emitProb {n : ℕ} {Msg : Type}
    (P : PlainAnonProtocol n Msg) (sched : List (AnonSchedStep n))
    (C : Finset (Fin (n + 1))) (κ : ℕ) (c : Fin (n + 1)) (m : List Bool) : ℝ≥0 :=
  Game.succProbability
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) C (senderEmitEnv sched c m) κ []).eval

/-! ### Query budgets -/

private theorem isQueryBounded_runAnonSched {n : ℕ} {Msg : Type} (c : Fin (n + 1))
    (sched : List (AnonSchedStep n)) :
    OracleComp.IsQueryBounded (runAnonSched (Msg := Msg) c sched) sched.length := by
  induction sched with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons st rest ih =>
    cases st with
    | clientInput x =>
      exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (c, x)))).bind
        fun _ => ih).mono (by simp only [List.length_cons, Nat.add_comm, le_rfl])
    | otherInput j x =>
      exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (j, x)))).bind
        fun _ => ih).mono (by simp only [List.length_cons, Nat.add_comm, le_rfl])
    | deliverClient idx =>
      exact ((OracleComp.IsCostBounded.query
        (Sum.inr (Sum.inr (Sum.inr (PlainAnonNetQ.deliver c idx))))).bind
        fun _ => ih).mono (by simp only [List.length_cons, Nat.add_comm, le_rfl])
    | deliverOther src idx =>
      exact ((OracleComp.IsCostBounded.query
        (Sum.inr (Sum.inr (Sum.inr (PlainAnonNetQ.deliver src idx))))).bind
        fun _ => ih).mono (by simp only [List.length_cons, Nat.add_comm, le_rfl])

/-- `senderEmitEnv sched c m` makes at most `sched.length + 2` total calls (zero private coins). -/
theorem isQueryBounded_senderEmitEnv {n : ℕ} {Msg : Type} (sched : List (AnonSchedStep n))
    (c : Fin (n + 1)) (m : List Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (senderEmitEnv (Msg := Msg) sched c m κ z) (sched.length + 2) := by
  have htail : OracleComp.IsQueryBounded
      (queryAdv (n := n + 1) (In := AnonInput) (Out := AnonOutput)
        (AdvQ := RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
        (AdvR := RoutedNetR AnonOutput (PlainAnonNetR n Msg))
        (Sum.inr (PlainAnonNetQ.readOutbox c)) >>= fun r =>
        match r with
        | Sum.inr (.outbox pkts) => pure !pkts.isEmpty
        | _ => pure false) 1 := by
    refine ((OracleComp.IsCostBounded.query
      (Sum.inr (Sum.inr (Sum.inr (PlainAnonNetQ.readOutbox (Msg := Msg) c))))).bind fun r =>
      ?_).mono (Nat.le_of_eq (Nat.add_zero 1))
    rcases r with _ | (_ | _) <;> exact OracleComp.IsCostBounded.pure _ 0
  have h1 := (OracleComp.IsCostBounded.query
    (Sum.inr (Sum.inl (c, AnonInput.sendReq m)))).bind fun _ =>
      (isQueryBounded_runAnonSched (Msg := Msg) c sched).bind fun _ => htail
  exact h1.mono (by omega)

/-- Constant polynomial call budget `C (sched.length + 2)` for `senderEmitEnv`. -/
theorem senderEmitEnv_polyBounded {n : ℕ} {Msg : Type} (sched : List (AnonSchedStep n))
    (c : Fin (n + 1)) (m : List Bool) :
    (senderEmitEnv (Msg := Msg) sched c m).PolyBounded (Polynomial.C (sched.length + 2)) :=
  fun κ z => by
    simpa only [Polynomial.eval_C] using isQueryBounded_senderEmitEnv (Msg := Msg) sched c m κ z

/-- Permuting party identities via `permuteEnv sigma` preserves pointwise `IsQueryBounded`. -/
theorem isQueryBounded_permuteEnv {n : ℕ} {In Out AdvQ AdvR : Type} (σ : Equiv.Perm (Fin n))
    {Z : Environment n In Out AdvQ AdvR} {κ q : ℕ} {z : List Bool}
    (hZ : OracleComp.IsQueryBounded (Z κ z) q) :
    OracleComp.IsQueryBounded (permuteEnv σ Z κ z) q :=
  OracleComp.IsCostBounded.interpret
    (fun | .inl _ | .inr (.inl _) | .inr (.inr _) => .query _) hZ

/-! ### Single-step routing interface lemmas -/

section Routing

variable {n : ℕ} {Msg : Type}

/-- Party-port transition unfolding for `corruptRouter C (P.toProtocol kappa C)`. -/
theorem plainAnon_handle_party (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) (i : Fin (n + 1)) (x : AnonInput)
    (s : DistributedState (n + 1) P.PartyState (PlainAnonNetState n Msg)) :
    ((corruptRouter C (P.toProtocol κ C)).handle (.inl (i, x))).run s =
      if i ∈ C then pure (none, s)
      else ProbOracleComp.sample (do
        let res ← P.step κ i x (s.parties i) (s.net.inbox i)
        return (res.out,
          { parties := Function.update s.parties i res.state
            net :=
              { inbox := Function.update s.net.inbox i []
                outbox := Function.update s.net.outbox i (s.net.outbox i ++ res.sent) } })) := by
  by_cases hi : i ∈ C
  · simp only [corruptRouter_handle_inl_of_mem _ _ hi, hi, ↓reduceIte]
    rfl
  · simp only [corruptRouter_handle_inl_of_notMem _ _ hi, hi, ↓reduceIte,
      PlainAnonProtocol.toProtocol, DistributedProtocol.toProtocol, DistributedProtocol.toMachine,
      PlainAnonProtocol.toDistributed, StateT.run, ProbOracleComp.sample_bind,
      ProbOracleComp.sample_pure, bind_assoc, pure_bind]
    rfl

/-- Network-port transition unfolding for `corruptRouter C (P.toProtocol kappa C)`. -/
theorem plainAnon_handle_net (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) (q : PlainAnonNetQ n Msg)
    (s : DistributedState (n + 1) P.PartyState (PlainAnonNetState n Msg)) :
    ((corruptRouter C (P.toProtocol κ C)).handle (.inr (.inr q))).run s =
      pure (.inr (plainAnonNetStep q s.net).1, { s with net := (plainAnonNetStep q s.net).2 }) := by
  simp only [corruptRouter_handle_inr_inr, PlainAnonProtocol.toProtocol,
    DistributedProtocol.toProtocol, DistributedProtocol.toMachine, PlainAnonProtocol.toDistributed,
    StateT.run, ProbOracleComp.sample_pure, pure_bind]
  rfl

/-- Activating any party `i != c` preserves `outbox c` on every support transition. -/
theorem plainAnon_outbox_preserve_party (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) {c i : Fin (n + 1)} (hic : i ≠ c) (x : AnonInput)
    (s : DistributedState (n + 1) P.PartyState (PlainAnonNetState n Msg))
    (out : Option AnonOutput)
    (s' : DistributedState (n + 1) P.PartyState (PlainAnonNetState n Msg))
    (h : (out, s') ∈ (Machine.closeEval
      (((corruptRouter C (P.toProtocol κ C)).handle (.inl (i, x))).run s)).support) :
    s'.net.outbox c = s.net.outbox c := by
  rw [plainAnon_handle_party] at h
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte] at h
    uc_norm at h
    cases (PMF.mem_support_pure_iff _ _).mp h
    rfl
  · simp only [hi, ↓reduceIte] at h
    uc_norm at h
    supp_cases h with ⟨res, _, hEq⟩
    cases (PMF.mem_support_pure_iff _ _).mp hEq
    exact Function.update_of_ne hic.symm _ _

/-- No network query modifies any party's sender-tagged outbox. -/
theorem plainAnon_outbox_preserve_net (c : Fin (n + 1)) (q : PlainAnonNetQ n Msg)
    (ns : PlainAnonNetState n Msg) :
    (plainAnonNetStep q ns).2.outbox c = ns.outbox c := by
  cases q with
  | readOutbox _ => rfl
  | deliver src idx =>
    dsimp only [plainAnonNetStep]
    cases (ns.outbox src)[idx]? with
    | none => rfl
    | some _ => rfl
  | inject _ _ => rfl

/-- Closed-evaluation unfolding of a sender-tagged network query through `corruptRouter`. -/
theorem plainAnon_closeEval_net (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) (q : PlainAnonNetQ n Msg) (s : (corruptRouter C (P.toProtocol κ C)).State) :
    Machine.closeEval (((corruptRouter C (P.toProtocol κ C)).handle (.inr (.inr q))).run s) =
      PMF.pure
        ((.inr (plainAnonNetStep q s.net).1 : RoutedNetR AnonOutput (PlainAnonNetR n Msg)),
          ({ s with net := (plainAnonNetStep q s.net).2 } :
            (corruptRouter C (P.toProtocol κ C)).State)) := by
  have h : ((corruptRouter C (P.toProtocol κ C)).handle (.inr (.inr q))).run s =
      pure
        ((.inr (plainAnonNetStep q s.net).1 : RoutedNetR AnonOutput (PlainAnonNetR n Msg)),
          ({ s with net := (plainAnonNetStep q s.net).2 } :
            (corruptRouter C (P.toProtocol κ C)).State)) :=
    plainAnon_handle_net P C κ q s
  rw [h]
  rfl

/-- Executing a `c1 <-> c2`-permuted valid schedule from a state with empty `outbox c1` leaves
`outbox c1` empty on every supported final state. -/
theorem plainAnon_outbox_empty_after_permuted_sched (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) (κ : ℕ) {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    (s : DistributedState (n + 1) P.PartyState (PlainAnonNetState n Msg))
    (hempty : s.net.outbox c₁ = []) :
    ∀ u s', (u, s') ∈ (Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
      (OracleComp.interpret
        (sumHandler
          (fun k => OracleComp.query (spec := probOracleSpec
            (execSpec (n + 1) AnonInput AnonOutput
              (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
              (RoutedNetR AnonOutput (PlainAnonNetR n Msg)))) (.inl k))
          (fun
            | .inl (i, x) =>
              ProbOracleComp.query (spec := execSpec (n + 1) AnonInput AnonOutput
                (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
                (RoutedNetR AnonOutput (PlainAnonNetR n Msg))) (.inl (Equiv.swap c₁ c₂ i, x))
            | .inr a =>
              ProbOracleComp.query (spec := execSpec (n + 1) AnonInput AnonOutput
                (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
                (RoutedNetR AnonOutput (PlainAnonNetR n Msg))) (.inr a)))
        (runAnonSched (Msg := Msg) c₁ sched)) s)).support →
      s'.net.outbox c₁ = [] := by
  induction sched generalizing s with
  | nil =>
    intro u s' h
    uc_norm [runAnonSched] at h
    cases (PMF.mem_support_pure_iff _ _).mp h
    exact hempty
  | cons st rest ih =>
    intro u s' h
    have hst : st.Valid c₁ c₂ := hsched st (List.mem_cons_self ..)
    have hrest : ∀ st' ∈ rest, st'.Valid c₁ c₂ := fun st' hm =>
      hsched st' (List.mem_cons_of_mem _ hm)
    cases st with
    | clientInput x =>
      simp only [runAnonSched, queryParty, ProbOracleComp.query, OracleComp.interpret_bind,
        OracleComp.interpret_query, sumHandler] at h
      uc_norm at h
      supp_cases h with ⟨⟨out, s₁⟩, hs₁, hs₂⟩
      have hsw : Equiv.swap c₁ c₂ c₁ ≠ c₁ := by rw [Equiv.swap_apply_left]; exact hne.symm
      exact ih hrest s₁
        ((plainAnon_outbox_preserve_party P C κ hsw x s out s₁ hs₁).trans hempty) u s' hs₂
    | otherInput j x =>
      simp only [runAnonSched, queryParty, ProbOracleComp.query, OracleComp.interpret_bind,
        OracleComp.interpret_query, sumHandler] at h
      uc_norm at h
      supp_cases h with ⟨⟨out, s₁⟩, hs₁, hs₂⟩
      have hsw : Equiv.swap c₁ c₂ j ≠ c₁ := by
        rw [Equiv.swap_apply_of_ne_of_ne hst.1 hst.2]; exact hst.1
      exact ih hrest s₁
        ((plainAnon_outbox_preserve_party P C κ hsw x s out s₁ hs₁).trans hempty) u s' hs₂
    | deliverClient idx =>
      simp only [runAnonSched, queryAdv, ProbOracleComp.query, OracleComp.interpret_bind,
        OracleComp.interpret_query, sumHandler] at h
      uc_norm at h
      erw [plainAnon_closeEval_net P C κ (.deliver c₁ idx) s] at h
      uc_norm at h
      exact ih hrest _ ((plainAnon_outbox_preserve_net c₁ _ s.net).trans hempty) u s' h
    | deliverOther src idx =>
      simp only [runAnonSched, queryAdv, ProbOracleComp.query, OracleComp.interpret_bind,
        OracleComp.interpret_query, sumHandler] at h
      uc_norm at h
      erw [plainAnon_closeEval_net P C κ (.deliver src idx) s] at h
      uc_norm at h
      exact ih hrest _ ((plainAnon_outbox_preserve_net c₁ _ s.net).trans hempty) u s' h

/-- `senderEmitEnv` ignores auxiliary input `z`, so its real execution is independent of `z`. -/
theorem exec_real_senderEmitEnv_aux_indep (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (sched : List (AnonSchedStep n)) (c : Fin (n + 1)) (m : List Bool) (κ : ℕ)
    (z₁ z₂ : List Bool) :
    exec P.toProtocol (dummyAdversary (n + 1) _ _) C (senderEmitEnv sched c m) κ z₁ =
      exec P.toProtocol (dummyAdversary (n + 1) _ _) C (senderEmitEnv sched c m) κ z₂ := rfl

end Routing

/-! ### Non-vacuous concrete witness (`directPlainAnonProtocol`) -/

/-- Minimal perfectly complete plain-model forwarding protocol (`Msg := List Bool`): client
`i != 0` on `.sendReq p` forwards `(0, p)` to issuer `0` and returns `some (.handle 0)`; issuer
`0` on `.pollReq` returns `some (.req 0 p)` from the head of its delivered inbox. -/
@[expose] def directPlainAnonProtocol (n : ℕ) : PlainAnonProtocol n (List Bool) where
  PartyState := PUnit
  initParty _ _ := pure PUnit.unit
  step _ i x _ inb :=
    if i = 0 then
      match x with
      | .pollReq =>
        match inb with
        | p :: _ => pure { state := PUnit.unit, sent := [], out := some (.req 0 p) }
        | [] => pure { state := PUnit.unit, sent := [], out := none }
      | _ => pure { state := PUnit.unit, sent := [], out := none }
    else
      match x with
      | .sendReq p => pure { state := PUnit.unit, sent := [(0, p)], out := some (.handle 0) }
      | _ => pure { state := PUnit.unit, sent := [], out := none }

private theorem directPlainAnonProtocol_router_init (n : ℕ) (C : Finset (Fin (n + 1))) (κ : ℕ) :
    (corruptRouter C ((directPlainAnonProtocol n).toProtocol κ C)).init =
      pure { parties := fun _ => PUnit.unit, net := PlainAnonNetState.empty } := by
  change ((directPlainAnonProtocol n).toProtocol κ C).init = _
  simp only [PlainAnonProtocol.toProtocol, DistributedProtocol.toProtocol,
    DistributedProtocol.toMachine, PlainAnonProtocol.toDistributed, directPlainAnonProtocol]
  rw [OracleComp.pi_pure]
  simp only [pure_bind]
  rfl

/-- `directPlainAnonProtocol n` achieves delivery completeness `1` on every payload `m` under the
1-step schedule `[.deliverClient 0]`. -/
theorem directPlainAnonProtocol_deliverProb_eq_one (n : ℕ) (C : Finset (Fin (n + 1))) (κ : ℕ)
    {c : Fin (n + 1)} (hc0 : c ≠ 0) (h0C : (0 : Fin (n + 1)) ∉ C) (hcC : c ∉ C)
    (m : List Bool) :
    (directPlainAnonProtocol n).deliverProb [.deliverClient 0] C κ c m = 1 := by
  let P := directPlainAnonProtocol n
  let s₀ : DistributedState (n + 1) P.PartyState (PlainAnonNetState n (List Bool)) :=
    { parties := fun _ => PUnit.unit, net := PlainAnonNetState.empty }
  let s₁ : DistributedState (n + 1) P.PartyState (PlainAnonNetState n (List Bool)) :=
    { parties := fun _ => PUnit.unit
      net := { inbox := fun _ => [], outbox := Function.update (fun _ => []) c [(0, m)] } }
  let s₂ : DistributedState (n + 1) P.PartyState (PlainAnonNetState n (List Bool)) :=
    { parties := fun _ => PUnit.unit
      net :=
        { inbox := Function.update (fun _ => []) 0 [m]
          outbox := Function.update (fun _ => []) c [(0, m)] } }
  have h1 : ((corruptRouter C (P.toProtocol κ C)).handle (.inl (c, .sendReq m))).run s₀ =
      pure (some (.handle 0), s₁) := by
    rw [plainAnon_handle_party]
    simp only [P, directPlainAnonProtocol, hcC, hc0, ↓reduceIte, s₀, s₁, PlainAnonNetState.empty,
      Function.update_eq_self, List.nil_append, ProbOracleComp.sample_pure, pure_bind]
    rfl
  have h2 : ((corruptRouter C (P.toProtocol κ C)).handle (.inr (.inr (.deliver c 0)))).run s₁ =
      pure (.inr .ack, s₂) := by
    rw [plainAnon_handle_net]
    simp only [plainAnonNetStep, s₁, s₂, Function.update_self, List.getElem?_cons_zero,
      List.nil_append]
    rfl
  have h3 : ((corruptRouter C (P.toProtocol κ C)).handle (.inl (0, .pollReq))).run s₂ =
      pure (some (.req 0 m), s₁) := by
    rw [plainAnon_handle_party]
    simp only [P, directPlainAnonProtocol, h0C, ↓reduceIte, s₁, s₂, Function.update_self,
      Function.update_idem, Function.update_eq_self, List.append_nil, ProbOracleComp.sample_pure,
      pure_bind]
    rfl
  rw [PlainAnonProtocol.deliverProb, exec_dummyAdversary]
  uc_norm [Machine.run, Machine.link, directPlainAnonProtocol_router_init, deliverCheckEnv,
    runAnonSched, queryParty, queryAdv]
  change Game.succProbability ((Machine.closeEval (((corruptRouter C (P.toProtocol κ C)).handle
      (.inl (c, .sendReq m))).run s₀)).bind fun a => _) = 1
  rw [h1]
  uc_norm
  rw [h2]
  uc_norm
  rw [h3]
  uc_norm [isReqPayload]
  exact Game.succProbability_pure_true

/-- `directPlainAnonProtocol n` emits a sender-tagged packet with probability `1` on every payload
`m` under `[.deliverClient 0]`. -/
theorem directPlainAnonProtocol_emitProb_eq_one (n : ℕ) (C : Finset (Fin (n + 1))) (κ : ℕ)
    {c : Fin (n + 1)} (hc0 : c ≠ 0) (hcC : c ∉ C) (m : List Bool) :
    (directPlainAnonProtocol n).emitProb [.deliverClient 0] C κ c m = 1 := by
  let P := directPlainAnonProtocol n
  let s₀ : DistributedState (n + 1) P.PartyState (PlainAnonNetState n (List Bool)) :=
    { parties := fun _ => PUnit.unit, net := PlainAnonNetState.empty }
  let s₁ : DistributedState (n + 1) P.PartyState (PlainAnonNetState n (List Bool)) :=
    { parties := fun _ => PUnit.unit
      net := { inbox := fun _ => [], outbox := Function.update (fun _ => []) c [(0, m)] } }
  let s₂ : DistributedState (n + 1) P.PartyState (PlainAnonNetState n (List Bool)) :=
    { parties := fun _ => PUnit.unit
      net :=
        { inbox := Function.update (fun _ => []) 0 [m]
          outbox := Function.update (fun _ => []) c [(0, m)] } }
  have h1 : ((corruptRouter C (P.toProtocol κ C)).handle (.inl (c, .sendReq m))).run s₀ =
      pure (some (.handle 0), s₁) := by
    rw [plainAnon_handle_party]
    simp only [P, directPlainAnonProtocol, hcC, hc0, ↓reduceIte, s₀, s₁, PlainAnonNetState.empty,
      Function.update_eq_self, List.nil_append, ProbOracleComp.sample_pure, pure_bind]
    rfl
  have h2 : ((corruptRouter C (P.toProtocol κ C)).handle (.inr (.inr (.deliver c 0)))).run s₁ =
      pure (.inr .ack, s₂) := by
    rw [plainAnon_handle_net]
    simp only [plainAnonNetStep, s₁, s₂, Function.update_self, List.getElem?_cons_zero,
      List.nil_append]
    rfl
  have h3 : ((corruptRouter C (P.toProtocol κ C)).handle (.inr (.inr (.readOutbox c)))).run s₂ =
      pure (.inr (.outbox [(0, m)]), s₂) := by
    rw [plainAnon_handle_net]
    simp only [plainAnonNetStep, s₂, Function.update_self]
    rfl
  rw [PlainAnonProtocol.emitProb, exec_dummyAdversary]
  uc_norm [Machine.run, Machine.link, directPlainAnonProtocol_router_init, senderEmitEnv,
    runAnonSched, queryParty, queryAdv]
  change Game.succProbability ((Machine.closeEval (((corruptRouter C (P.toProtocol κ C)).handle
      (.inl (c, .sendReq m))).run s₀)).bind fun a => _) = 1
  rw [h1]
  uc_norm
  rw [h2]
  uc_norm
  rw [h3]
  uc_norm
  exact Game.succProbability_pure_true

end Cslib.Crypto.Protocols.UC
