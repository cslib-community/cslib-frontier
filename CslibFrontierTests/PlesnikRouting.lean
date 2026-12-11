/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Routing
meta import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Routing

/-! Check simultaneous crossings and repeated labels in the parallel routing schedule. -/

set_option linter.hashCommand false

open Cslib.Complexity.Plesnik.Layout

-- These crossings use lanes 0–1 and 2–3 in the same column.
#guard [0, 2] ∈ layers ([0, 1, 2, 3] : List Nat) [3, 2, 1, 0]

#guard route (layers ([0, 1, 0, 2] : List Nat) [2, 0, 0, 1]).flatten [0, 1, 0, 2] ==
  [2, 0, 0, 1]
