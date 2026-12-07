/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Configuration.lean`)

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Configuration
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi

/-!
# Multi-tape Turing machine actions

A stationary action changes only the control state. With finitely many symbols and control
states, there are finitely many one-step multi-tape Turing machine actions.

## Main definitions

* `Turing.Action.idle`: the stationary action with a specified successor state.

## Main results

* `Turing.Action.instFinite`: `Finite (Turing.Action k Symbol State)` when `Symbol` and `State`
  are finite.
-/

@[expose] public section

namespace Turing

universe u v

/-- A stationary tape action with no writes or output and the specified successor state. -/
def Action.idle {k : ℕ} {Symbol : Type u} {State : Type v} (next : Option State) :
    Action k Symbol State :=
  ⟨0, fun _ => (none, 0), none, next⟩

/-- A stationary action changes only the control state of the configuration. -/
theorem Action.apply_idle {k : ℕ} {Symbol : Type u} {State : Type v} {input : List Symbol}
    (next : Option State) (cfg : Cfg k Symbol State input) :
    (Action.idle next).apply cfg = cfg.withState next := by
  simp [Action.idle, Action.apply, Cfg.withState]

/-- With finitely many states and symbols, there are finitely many actions. -/
instance Action.instFinite {k : ℕ} {Symbol State : Type*} [Finite Symbol] [Finite State] :
    Finite (Action k Symbol State) :=
  Finite.of_injective
    (fun a : Action k Symbol State => (a.inputTape, a.workTapes, a.output, a.state))
    fun a b h => by
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl

end Turing
