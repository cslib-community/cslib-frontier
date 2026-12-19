/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Stateful open-oracle simulation preserving private randomness

`prog.simulateState handler` runs `prog : ProbOracleComp spec α` against a stateful handler
`handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)` that may both maintain state
in `σ` and issue queries to an outer oracle interface `spec'`, while forwarding every private
uniform draw of `prog` without modifying the handler state.

This is the open-oracle stateful counterpart of `Cslib.ProbOracleComp.runState` (which interprets
into closed `StateT σ ProbComp`) and `Cslib.ProbOracleComp.simulate` (which substitutes external
calls statelessly into `ProbOracleComp spec'`).

## Main definitions

* `Cslib.ProbOracleComp.simulateState`: run a probabilistic oracle program against a stateful
  handler over another oracle interface, preserving private uniform sampling.

## Main results

* `Cslib.ProbOracleComp.simulateState_pure`, `simulateState_bind`, `simulateState_map`,
  `simulateState_query`, `simulateState_sample`: `simulateState` is a monad morphism forwarding
  private samples without changing the handler state.
* `Cslib.ProbOracleComp.run_simulateState`: running a stateful simulation against a stateless
  `ProbComp` oracle runs `prog` statefully against the evaluated handler (`runState`).
* `Cslib.ProbOracleComp.simulateState_simulate`: composing a stateless substitution with a stateful
  simulation pushes the stateful simulation into the substitution handler.
* `Cslib.ProbOracleComp.runWith_simulateState`: running a stateful simulation against an external
  stateful `PMF` oracle collapses to one `runWith` over the joint state.
-/

public section

namespace Cslib.ProbOracleComp

open OracleComp (sumHandler)

variable {Query Query' σ α β : Type} {spec : Query → Type} {spec' : Query' → Type}

/-- Run a probabilistic oracle program `prog` against a stateful handler over another oracle
interface, forwarding private uniform draws without modifying the handler state. -/
@[expose] def simulateState (prog : ProbOracleComp spec α)
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)) :
    StateT σ (ProbOracleComp spec') α :=
  OracleComp.interpret
    (sumHandler
      (fun n s => sample (ProbComp.unifFin n) >>= fun r => pure (r, s))
      handler)
    prog

/-- Returning a value makes no call, draws no coins, and keeps the state. -/
@[simp, scoped grind =] theorem simulateState_pure (a : α)
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)) :
    (pure a : ProbOracleComp spec α).simulateState handler = pure a := rfl

/-- A sequenced program runs its first part, then the continuation from the state it reached. -/
@[simp, scoped grind =] theorem simulateState_bind (prog : ProbOracleComp spec α)
    (next : α → ProbOracleComp spec β)
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)) :
    (prog >>= next).simulateState handler =
      prog.simulateState handler >>= fun a => (next a).simulateState handler :=
  OracleComp.interpret_bind _ _ _

/-- Deterministic postprocessing commutes with stateful simulation. -/
@[simp, scoped grind =] theorem simulateState_map (f : α → β) (prog : ProbOracleComp spec α)
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)) :
    (f <$> prog).simulateState handler = f <$> prog.simulateState handler :=
  OracleComp.interpret_map _ _ _

/-- A single external query is answered by the stateful handler from the current state. -/
@[simp, scoped grind =] theorem simulateState_query (q : Query)
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)) :
    (query q : ProbOracleComp spec (spec q)).simulateState handler = handler q :=
  interpret_query _ _ _

/-- A private sample is forwarded unchanged to the outer oracle program and keeps the state. -/
@[simp, scoped grind =] theorem simulateState_sample (program : ProbComp α)
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)) (s : σ) :
    ((sample program : ProbOracleComp spec α).simulateState handler).run s =
      (·, s) <$> sample program := by
  induction program using OracleComp.induction with
  | pure a => rfl
  | query_bind n cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, sample_bind, sample_bind, simulateState_bind, StateT.run_bind,
      map_bind]
    have hq : ((sample (ProbComp.unifFin n) : ProbOracleComp spec (Fin (n + 1))).simulateState
        handler).run s = sample (ProbComp.unifFin n) >>= fun r => pure (r, s) := rfl
    change ((sample (ProbComp.unifFin n) : ProbOracleComp spec (Fin (n + 1))).simulateState
        handler).run s >>= _ = _
    rw [hq, bind_assoc]
    simp only [pure_bind, ih]
    rfl

/-- Running a stateful simulation against a stateless `ProbComp` oracle runs the program statefully
against the evaluated handler. -/
theorem run_simulateState (prog : ProbOracleComp spec α)
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (oracle : (q : Query') → ProbComp (spec' q)) (s : σ) :
    ((prog.simulateState handler).run s).run oracle =
      (prog.runState fun q state => ((handler q).run state).run oracle).run s := by
  have hf : IsMonadHom (ProbOracleComp spec') ProbComp (·.run oracle) :=
    PFunctor.FreeM.isMonadHom_liftM _
  rw [simulateState, runState, OracleComp.map_run_interpret hf]
  congr 2
  funext q state
  cases q with
  | inl k => simp [sumHandler, StateT.lift, ProbOracleComp.run, ProbComp.unifFin]
  | inr request => rfl

/-- Composing a stateless oracle substitution with a stateful simulation pushes the stateful
simulation into the substitution handler. -/
theorem simulateState_simulate {Query'' : Type} {spec'' : Query'' → Type}
    (sub : (q : Query) → ProbOracleComp spec' (spec q))
    (handler : (q : Query') → StateT σ (ProbOracleComp spec'') (spec' q))
    (prog : ProbOracleComp spec α) :
    (simulate sub prog).simulateState handler =
      prog.simulateState fun q => (sub q).simulateState handler :=
  interpret_simulate _ handler sub prog

/-- Running a stateful simulation against an external stateful `PMF` oracle collapses to a single
`runWith` over the joint state of the handler and the external oracle. -/
theorem runWith_simulateState {External : Type}
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (oracle : (q : Query') → StateT External PMF (spec' q))
    (prog : ProbOracleComp spec α) (s : σ) (e : External) :
    runWith oracle ((prog.simulateState handler).run s) e =
      (runWith (fun q state =>
          (runWith oracle ((handler q).run state.1) state.2).map
            (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)))
        prog (s, e)).map (fun ⟨a, b, c⟩ => ((a, b), c)) :=
  runWith_run_interpret handler oracle prog s e

end Cslib.ProbOracleComp
