/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: local-only (tests)

-- Reduce the private workers in executable checks.
import all CslibFrontier.Algorithms.Lean.ChordalColoring.PolyTime

/-! # Executable chordal recognition and coloring tests -/

set_option linter.privateModule false

open Cslib.Complexity Cslib.Algorithms.Lean.ChordalColoring Turing.MultiTapeTM

private def fan : Graph :=
  ⟨[0, 1, 2, 3, 4], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)]⟩

private def square : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩

example : lexBFSGraph fan = [0, 1, 2, 3, 4] := by decide

example : chordalColorsGraph fan = [(4, 2), (3, 1), (2, 2), (1, 1), (0, 0)] := by decide

example : isChordalDecide fan = true ∧
    chordalKColoringDecide ⟨fan, 3⟩ = true ∧
    chordalKColoringDecide ⟨fan, 2⟩ = false := by decide

-- Colorability does not imply chordality.
example : isChordalDecide square = false ∧
    chordalKColoringDecide ⟨square, 4⟩ = false := by decide

example : chordalKColoringDecide ⟨⟨[], []⟩, 0⟩ = true ∧
    chordalKColoringDecide ⟨⟨[7], []⟩, 0⟩ = false ∧
    chordalKColoringDecide ⟨⟨[7], []⟩, 1⟩ = true := by decide

-- Duplicate vertices, loops, and reversed edges.
example : chordalKColoringDecide ⟨⟨[0, 1, 0], [(0, 0), (1, 0)]⟩, 2⟩ = true ∧
    chordalKColoringDecide ⟨⟨[0, 1, 0], [(0, 0), (1, 0)]⟩, 1⟩ = false := by decide

-- Undeclared endpoints are ignored.
example : chordalKColoringDecide ⟨⟨[0, 1], [(0, 8), (8, 1)]⟩, 1⟩ = true := by decide

-- Binary color bounds are not enumerated.
example : chordalKColoringDecide ⟨fan, 2 ^ 80⟩ = true := by decide

-- Binary vertex identifiers are not enumerated.
example : chordalKColoringDecide ⟨⟨[0, 2 ^ 80], [(0, 2 ^ 80)]⟩, 2⟩ = true := by decide
