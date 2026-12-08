/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses

/-! # Streaming list-pass combinators: boundary witnesses -/

open Turing.MultiTapeTM

-- Boundary witnesses for `streamEvens` and `pairAdjacent` (empty, singleton, even, odd lengths).
example : streamEvens ([] : List ℕ) = [] := rfl
example : streamEvens [7] = [7] := rfl
example : streamEvens [1, 2, 3, 4] = [1, 3] := rfl
example : streamEvens [1, 2, 3, 4, 5] = [1, 3, 5] := rfl

example : pairAdjacent (· + ·) ([] : List ℕ) = [] := rfl
example : pairAdjacent (· + ·) [7] = [] := rfl
example : pairAdjacent (· + ·) [1, 2, 3, 4] = [3, 7] := rfl
example : pairAdjacent (· + ·) [1, 2, 3, 4, 5] = [3, 7] := rfl
