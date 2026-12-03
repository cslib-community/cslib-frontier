/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Simulation

/-!
# Repeating a machine until a work cell is blank

The loop returns to a stationary blank test whenever its body halts. The test is a single pure
transition under any choice mechanism, while the body retains its original choices and oracle
channels. This generalizes the fair-coin table in `Probabilistic.Loop`.
-/

namespace Turing.MultiTapeMachine

open Cslib MultiTapeTM

universe u v

variable {k : ℕ} {Symbol State Oracle : Type} {Choose : Type → Type v} {input : List Symbol}

namespace RepeatUntilBlank

/-- A stationary action changes only the control state. -/
@[expose] public def idle {S : Type} (q : Option S) : Turing.Action k Symbol S :=
  ⟨0, fun _ => (none, 0), none, q⟩

/-- Restart the body at a nonblank cell, and halt at a blank cell. -/
@[expose] public def checkAction (i : Fin k) (initial : State) (work : Fin k → Option Symbol) :
    Action k Symbol (State ⊕ Unit) Oracle :=
  .step (idle ((work i).map fun _ => .inl initial)) (fun _ => none) (fun _ => 0)

/-- Identify a body configuration with its running state or, after halting, the blank test. -/
@[expose] public def runConfig (cfg : Config k Symbol State Oracle input) :
    Config k Symbol (State ⊕ Unit) Oracle input :=
  { cfg with tapes := cfg.tapes.mapState (handOver ()) }

end RepeatUntilBlank

/-- Repeat a body, testing a work cell after each halt. The body runs at least once. -/
@[expose] public def repeatUntilBlank [Functor Choose] [Pure Choose] (i : Fin k)
    (body : MultiTapeMachine k Symbol State Oracle Choose) :
    MultiTapeMachine k Symbol (State ⊕ Unit) Oracle Choose where
  initial := .inl body.initial
  tr state symbol work answer := match state with
    | .inl q => Sequential.leftAction () <$> body.tr q symbol work answer
    | .inr () => pure (RepeatUntilBlank.checkAction i body.initial work)

namespace RepeatUntilBlank

/-- Begin with the blank test, so a blank starting cell performs no body rounds. -/
@[expose] public def startAtCheck [Functor Choose] [Pure Choose] (i : Fin k)
    (body : MultiTapeMachine k Symbol State Oracle Choose) :
    MultiTapeMachine k Symbol (State ⊕ Unit) Oracle Choose :=
  { repeatUntilBlank i body with initial := .inr () }

/-- The initial-state selector does not change executions from a supplied configuration. -/
public theorem runConfigFrom_startAtCheck {Query : Type u} {spec : OracleSpec.{u, 0} Query}
    [Functor Choose] [Pure Choose] [DecidableEq Oracle] (i : Fin k)
    (body : MultiTapeMachine k Symbol State Oracle Choose)
    (choose : {α : Type} → Choose α → OracleComp spec α)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol)) (fuel : ℕ)
    (cfg : Config k Symbol (State ⊕ Unit) Oracle input) :
    (startAtCheck i body).runConfigFrom choose query fuel cfg =
      (repeatUntilBlank i body).runConfigFrom choose query fuel cfg :=
  (runConfigFrom_map (repeatUntilBlank i body) (startAtCheck i body) choose choose query query
    id (fun _ => (id_map _).symm) fuel cfg).trans (id_map _)

/-- At a live body state the loop executes the same one-step program, moving its halt to the
blank test. -/
public theorem runConfigFrom_one {Query : Type u} {spec : OracleSpec.{u, 0} Query}
    [Functor Choose] [Pure Choose] [DecidableEq Oracle] (i : Fin k)
    (body : MultiTapeMachine k Symbol State Oracle Choose)
    (choose : {α : Type} → Choose α → OracleComp spec α)
    (hchoose : ∀ {α β : Type} (f : α → β) (choices : Choose α),
      choose (f <$> choices) = f <$> choose choices)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (cfg : Config k Symbol State Oracle input) (h : cfg.tapes.state ≠ none) :
    (repeatUntilBlank i body).runConfigFrom choose query 1 (runConfig cfg) =
      runConfig <$> body.runConfigFrom choose query 1 cfg := by
  cases hs : cfg.tapes.state with
  | none => exact (h hs).elim
  | some state =>
    simp only [runConfigFrom, runConfig, Cfg.mapState, hs, handOver, Option.elim_some,
      Cfg.inputSymbol, repeatUntilBlank, hchoose, bind_map_left, map_bind]
    congr 1 with action : 1
    cases action <;> simp [Sequential.leftAction, runConfig, Config.step, Config.receive,
      Turing.Action.apply, Cfg.mapState, handOver]

end RepeatUntilBlank

end Turing.MultiTapeMachine
