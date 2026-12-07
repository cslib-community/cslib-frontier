/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.MatrixMult.Basic

/-!
# Tests for monotone Boolean matrix multiplication and circuit surgery
-/

namespace CslibFrontierTests.Computability.Circuit.Monotone.MatrixMult.Basic

open Cslib.Circuits.Monotone
open Cslib.Circuits.Monotone.MatrixMult

example : orCost Op.or = 1 := rfl
example : orCost Op.and = 0 := rfl

/-- Test boolean matrix multiplication circuit size and costs for small parameters. -/
example : (boolMatMulCircuit 1 1 1 (by decide)).size = 1 := by
  exact boolMatMulCircuit_size 1 1 1 (by decide)

example : (boolMatMulCircuit 1 1 1 (by decide)).program.cost andCost = 1 := by
  exact boolMatMulCircuit_andCost 1 1 1 (by decide)

example : (boolMatMulCircuit 1 1 1 (by decide)).program.cost orCost = 0 := by
  exact boolMatMulCircuit_orCost 1 1 1 (by decide)

end CslibFrontierTests.Computability.Circuit.Monotone.MatrixMult.Basic
