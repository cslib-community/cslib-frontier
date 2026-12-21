/-
Copyright (c) 2026 Bolton Bailey, Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger, Christian Reitwiessner
-/

import CslibFrontier.Algorithms.Reachability.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.SavitchWalk
import CslibFrontier.Foundations.Data.BitString.Counter

/-!
# Tests: Savitch midpoint reachability and walk stacks

Concrete kernel-checked runs of `reach`, `midpoint`, `Walk.step`, and stack unwinding on a
4-vertex directed path, disconnected halves, unreachable fallback, and trivial depth-0 walks.
-/

namespace CslibFrontierTests.Savitch

open Cslib Cslib.Reachability Cslib.Reachability.Walk

/-- The path `00 → 10 → 01 → 11` through the words of width two, in counter order. -/
private def path (u v : List Bool) : Bool :=
  !u.all id && decide (BitString.increment u = v)

/-- Edges between words with the same last bit: `{00, 10}` and `{01, 11}` are disconnected. -/
private def halves (u v : List Bool) : Bool := decide (u.getLast? = v.getLast?)

-- Midpoint reachability across depths 0, 1, 2, 3, disconnected halves, and empty/trivial walks.
example :
    reach path 2 0 [false, false] [true, false] = true ∧
    reach path 2 0 [false, false] [false, true] = false ∧
    reach path 2 1 [false, false] [false, true] = true ∧
    reach path 2 1 [false, false] [true, true] = false ∧
    reach path 2 2 [false, false] [true, true] = true ∧
    reach path 2 3 [true, true] [false, false] = false ∧
    reach halves 2 1 [false, false] [true, false] = true ∧
    reach halves 2 3 [false, false] [true, true] = false ∧
    reach (fun _ _ => false) 2 0 [true, false] [true, false] = true ∧
    reach (fun _ _ => false) 2 0 [true, false] [false, true] = false ∧
    reach (fun _ _ => false) 0 3 [] [] = true := by
  decide

example :
    Relation.RelatesWithinSteps
      (fun a b => a.length = 2 ∧ b.length = 2 ∧ path a b = true) [false, false] [true, true]
      (2 ^ 2) ∧
    ¬Relation.RelatesWithinSteps
      (fun a b => a.length = 2 ∧ b.length = 2 ∧ path a b = true) [false, false] [true, true]
      (2 ^ 1) ∧
    ¬Relation.RelatesWithinSteps
      (fun a b => a.length = 2 ∧ b.length = 2 ∧ halves a b = true) [false, false] [true, true]
      (2 ^ 3) :=
  ⟨(reach_iff (w := 2) (u := [false, false]) (v := [true, true]) rfl rfl).mp (by decide),
    by rw [← reach_iff (w := 2) (u := [false, false]) (v := [true, true]) rfl rfl]; decide,
    by rw [← reach_iff (w := 2) (u := [false, false]) (v := [true, true]) rfl rfl]; decide⟩

-- Savitch walk midpoints, vertex trace, deepest stack, unreachable fallback, and stack unwinding.
example :
    midpoint path 2 1 [false, false] [true, true] = [true, false] ∧
    midpoint path 2 0 [true, false] [true, true] = [false, true] ∧
    (List.range 8).map (fun n => ((step path 2)^[n] ([false, false], [([true, true], 2)])).1) =
      [[false, false], [false, false], [false, false], [false, false], [true, false],
        [true, false], [false, true], [true, true]] ∧
    (step path 2)^[2] ([false, false], [([true, true], 2)]) =
      ([false, false], [([false, false], 0), ([true, false], 0), ([true, true], 1)]) ∧
    midpoint halves 2 0 [false, false] [true, true] = [false, false] ∧
    (step halves 2)^[2] ([false, false], [([true, true], 1)]) =
      ([false, false], [([true, true], 0)]) ∧
    (step halves 2)^[3] ([false, false], [([true, true], 1)]) = ([true, true], []) ∧
    halves [false, false] [true, true] = false ∧
    stackSteps [([true, false], 1), ([false, false], 0)] = 4 ∧
    (step path 2)^[4] ([false, false], [([true, false], 1), ([false, false], 0)]) =
      ([false, false], []) := by
  decide

end CslibFrontierTests.Savitch
