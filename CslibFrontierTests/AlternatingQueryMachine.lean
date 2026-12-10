/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.AlternatingQueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.AlternatingQueryMachine.Compiler

/-! Tests for the acceptance and compilation of alternating query machines: player roles,
non-acceptance of infinite plays, agreement with `NondeterministicQueryMachine.Accepts`, guessing
machine rejection/replay, and the native guess register. -/

set_option linter.privateModule false

namespace CslibFrontierTests.AlternatingQueryMachine

open Turing Turing.AlternatingQueryMachine

/-- From state `0`, the choice `true` leads to the accepting state `1` and the choice `false` to the
rejecting state `2`; the player of state `0` is `u`. -/
private def pick (u : Bool) : AlternatingQueryMachine (Fin 3) where
  init := 0
  query _ := 0
  next p := if p.2.2 then 1 else 2
  halted q := q != 0
  accept q := q == 1
  universal _ := u

/-- The existential player picks the accepting choice. -/
example : (pick false).Accepts [] :=
  AcceptsFrom.existsChoice true rfl rfl (AcceptsFrom.halt rfl rfl)

/-- With no universal state, acceptance coincides with `NondeterministicQueryMachine.Accepts`. -/
example : (pick false).toNondeterministicQueryMachine.Accepts [] :=
  ((pick false).accepts_iff_of_universal_eq_false [] fun _ => rfl).mp
    (AcceptsFrom.existsChoice true rfl rfl (AcceptsFrom.halt rfl rfl))

/-- The universal player may pick the rejecting choice. -/
example : ¬ (pick true).Accepts [] := by
  intro h
  rw [Accepts, acceptsFrom_iff] at h
  simp only [show (pick true).halted (pick true).init = false from rfl,
    show (pick true).universal (pick true).init = true from rfl, Bool.false_eq_true,
    ↓reduceIte] at h
  have h2 := h false
  rw [show (pick true).step [] (pick true).init false = 2 from rfl, acceptsFrom_iff] at h2
  simp only [show (pick true).halted 2 = true from rfl, ↓reduceIte] at h2
  exact absurd h2 (by decide)

/-- A universal state that loops forever. -/
private def loop : AlternatingQueryMachine Unit where
  init := ()
  query _ := 0
  next _ := ()
  halted _ := false
  accept _ := true
  universal _ := true

/-- An infinite play never accepts: acceptance is a least fixed point. -/
example : ¬ loop.Accepts [] := by
  have h (s : Unit) (hs : loop.AcceptsFrom [] s) : False := by
    induction hs with
    | halt hh _ => exact absurd hh (by simp [loop])
    | existsChoice _ _ hu _ _ => exact absurd hu (by simp [loop])
    | forallChoice _ _ _ ih => exact ih true
  exact h _

/-! ### Compilation and native guess register -/

section Compiler

open Turing.NondeterministicQueryMachine

/-- A wrong guess of the player (`false` at a universal state) halts the guessing machine in a
rejecting state. -/
example : (pick true).guess.step [] (0, none) false = (0, some false) ∧
    (pick true).guess.halted (0, some false) = true ∧
    (pick true).guess.accept (0, some false) = false := by
  decide

/-- A right guess is followed by a move of the guessed player, here to the rejecting state. -/
example : (pick true).guess.replay [] [true, false] (0, none) = (2, none) := by decide

/-- At an existential state the right guess is `false`, followed by the accepting move. -/
example : (pick false).guess.replay [] [false, true] (0, none) = (1, none) ∧
    (pick false).guess.accept (1, none) = true := by
  decide

/-- The guess register records a guess, and the following move clears it. -/
example : Native.nextGuess none true = some true ∧
    Native.nextGuess (Native.nextGuess none true) false = none := by
  decide

/-- Only the choice state with the recorded guess `true` is universal. -/
example :
    Native.isUniversal (SI := Unit) (SP := fun _ => Unit) (SF := Unit) (.choose, some true) = true ∧
    Native.isUniversal (SI := Unit) (SP := fun _ => Unit) (SF := Unit) (.choose, some false) =
      false ∧
    Native.isUniversal (SI := Unit) (SP := fun _ => Unit) (SF := Unit) (.choose, none) = false ∧
    Native.isUniversal (SI := Unit) (SP := fun _ => Unit) (SF := Unit) (.check, some true) =
      false :=
  ⟨rfl, rfl, rfl, rfl⟩

end Compiler

end CslibFrontierTests.AlternatingQueryMachine
