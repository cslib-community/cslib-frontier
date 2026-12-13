/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.AllToAll

/-!
# Synchronous Broadcast Combinator for Multiparty Protocols

This module defines broadcast as the special case of the all-to-all message layer
(`CslibFrontier.Crypto.Protocols.MPC.AllToAll`) in which the message does not depend on the
receiver. In `broadcastSteps m payload finish`, every sender `s : Fin m` sends the same
`payload s (st s) : Msg` to every receiver over `allToAllSchedule m Msg`, and each party `i`
outputs `finish i (st i) msgs` from the vector `msgs : Fin m → Msg` of all broadcast values.

It also packages the common one-oracle-round, one-broadcast-round unit-coin protocol pattern
(`oracleBroadcastProtocol`), its per-party view (`oracleBroadcastView`), and its execution
characterization (`evalWith_oracleBroadcastProtocol`), shared across hybrid protocols such as
Beaver multiplication, Beaver squaring, and `daBit` `B2A` conversion.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.broadcastSteps`: synchronous broadcast step combinator.
* `Cslib.Crypto.Protocols.MPC.oracleBroadcastView`,
  `Cslib.Crypto.Protocols.MPC.oracleBroadcastProtocol`: per-party view and deterministic
  (unit-coin) protocol combinator performing one full-participation oracle round followed by one
  all-to-all broadcast round.

## Main results

* `Cslib.Crypto.Protocols.MPC.evalWith_broadcastSteps`,
  `Cslib.Crypto.Protocols.MPC.outputAt_broadcastSteps`: specializations of
  `evalWith_allToAllStepsWith` and `outputAt_allToAllStepsWith` to `broadcastSteps`.
* `Cslib.Crypto.Protocols.MPC.evalWith_oracleBroadcastProtocol`: execution semantics of
  `oracleBroadcastProtocol` in any `MultiOracleWorld`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

/-- Synchronous broadcast step combinator: each party `s` broadcasts `payload s (st s)` to every
party, and each party `i` computes `finish i (st i) msgs` from the vector `msgs : Fin m → Msg` of
all broadcast values. -/
@[expose] def broadcastSteps (m : ℕ) {spec : MultiOracleSpec} {Msg : Type} [AddCommMonoid Msg]
    {State Out : Fin m → Type} (payload : (i : Fin m) → State i → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i) :
    Steps State Out (allToAllSchedule m (spec := spec) Msg) :=
  allToAllStepsWith m (fun s st _ => payload s st) finish

/-- Evaluating `broadcastSteps` in any world `W` deterministically delivers all broadcast values. -/
@[simp] theorem evalWith_broadcastSteps (m : ℕ) {spec : MultiOracleSpec} {Msg : Type}
    [AddCommMonoid Msg] {State Out : Fin m → Type}
    (payload : (i : Fin m) → State i → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) :
    (broadcastSteps m payload finish).evalWith W st =
      PMF.pure (fun i => receivedScheduleOfInbox i (fun s => payload s (st s)) (allPairs m)) :=
  evalWith_allToAllStepsWith m (fun s st _ => payload s st) finish W st

/-- On the transcript of the broadcast values `msgs`, party `i` outputs `finish i st_i msgs`. -/
@[simp] theorem outputAt_broadcastSteps (m : ℕ) {spec : MultiOracleSpec} {Msg : Type}
    [AddCommMonoid Msg] {State Out : Fin m → Type}
    (payload : (i : Fin m) → State i → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (i : Fin m) (st_i : State i) (msgs : Fin m → Msg) :
    (broadcastSteps m payload finish).outputAt i st_i
        (receivedScheduleOfInbox (spec := spec) i msgs (allPairs m)) =
      finish i st_i msgs :=
  outputAt_allToAllStepsWith m (fun s st _ => payload s st) finish i st_i msgs

/-- Party `i`'s `PartyView` in a one-oracle-round, one-broadcast-round unit-coin protocol,
assembling its input `x_i`, oracle answer `ans_i`, and received broadcast vector `msgs`. -/
@[expose] def oracleBroadcastView {spec : MultiOracleSpec} (op : spec.Op)
    {Input Msg : Type} (i : Fin (spec.arity op)) (x_i : Input) (ans_i : spec.Answer op i)
    (msgs : Fin (spec.arity op) → Msg) :
    PartyView (fun _ => Input) (fun _ => Unit)
      (.oracle op (Function.Embedding.refl (Fin (spec.arity op))) ::
        allToAllSchedule (spec.arity op) (spec := spec) Msg) i where
  input := x_i
  coins := ()
  received := (Round.receivedOracleRefl (spec := spec) (op := op) i ans_i,
    receivedScheduleOfInbox (spec := spec) i msgs (allPairs (spec.arity op)))

/-- Deterministic (unit-coin) synchronous protocol performing one full-participation oracle call
`op` along `Function.Embedding.refl` followed by one all-to-all broadcast round
(`broadcastSteps`). -/
@[expose] def oracleBroadcastProtocol {spec : MultiOracleSpec} (op : spec.Op)
    {Input Msg Out : Type} [AddCommMonoid Msg]
    (query : (i : Fin (spec.arity op)) → Input → spec.Query op i)
    (payload : (i : Fin (spec.arity op)) → Input → spec.Answer op i → Msg)
    (finish : (i : Fin (spec.arity op)) → (Fin (spec.arity op) → Msg) → spec.Answer op i → Out) :
    Protocol (spec.arity op) spec
      (.oracle op (Function.Embedding.refl (Fin (spec.arity op))) ::
        allToAllSchedule (spec.arity op) (spec := spec) Msg)
      (fun _ => Input) (fun _ => Unit) (fun _ => Out) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := spec.arity op) (spec := spec)
      (State := fun _ => Input × Unit) (Out := fun _ => Out)
      (op := op) (parties := Function.Embedding.refl (Fin (spec.arity op)))
      (sc := allToAllSchedule (spec.arity op) (spec := spec) Msg)
      (fun i st => query i st.1)
      (broadcastSteps (spec.arity op) (spec := spec) (Msg := Msg)
        (State := fun i => (Input × Unit) ×
          (Round.oracle (spec := spec) op
            (Function.Embedding.refl (Fin (spec.arity op)))).Received i)
        (Out := fun _ => Out)
        (fun i ((xi, _), recv) => payload i xi (recv i rfl))
        (fun i (_, recv) msgs => finish i msgs (recv i rfl)))

/-- Evaluating `oracleBroadcastProtocol` in any world `W` queries `W op` once, broadcasts
`payload j (x j) (ans j)` from every party `j`, and outputs `finish i msgs (ans i)`. -/
theorem evalWith_oracleBroadcastProtocol {spec : MultiOracleSpec} (op : spec.Op)
    {Input Msg Out : Type} [AddCommMonoid Msg]
    (query : (i : Fin (spec.arity op)) → Input → spec.Query op i)
    (payload : (i : Fin (spec.arity op)) → Input → spec.Answer op i → Msg)
    (finish : (i : Fin (spec.arity op)) → (Fin (spec.arity op) → Msg) → spec.Answer op i → Out)
    (W : MultiOracleWorld spec) (x : Fin (spec.arity op) → Input) :
    (oracleBroadcastProtocol op query payload finish).evalWith W x =
      (ProbComp.eval (W op (fun i => query i (x i)))).map fun ans =>
        let msgs : Fin (spec.arity op) → Msg := fun j => payload j (x j) (ans j)
        (fun i => oracleBroadcastView (spec := spec) op i (x i) (ans i) msgs,
         fun i => finish i msgs (ans i)) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin (spec.arity op) =>
    (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [oracleBroadcastProtocol, Steps.evalWith_oracle, evalWith_broadcastSteps,
    PMF.map_bind, PMF.pure_map]
  rw [PMF.map]
  refine congrArg (PMF.bind (ProbComp.eval (W op (fun i => query i (x i)))))
    (funext fun ans => congrArg PMF.pure ?_)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact PartyView.ext rfl rfl (Prod.ext (Round.deliverOracle_refl_eq (op := op) ans i) rfl)
  · simp only [Protocol.outputOfView, Steps.outputAt, outputAt_broadcastSteps]
    rfl

end Cslib.Crypto.Protocols.MPC
