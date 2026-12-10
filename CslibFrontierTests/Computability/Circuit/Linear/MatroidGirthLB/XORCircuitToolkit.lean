/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.XORCircuitToolkit

/-!
# Tests for XORCircuitToolkit

Concrete witness checks for `XORCircuitToolkit`.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.XORCircuitToolkit

open Cslib.Circuits.Linear.MatroidGirthLB

/-- Test that `zmod2_vec_add_self` holds on a constant vector. -/
example : (fun _ : Fin 2 => (1 : ZMod 2)) + (fun _ => 1) = 0 := by
  exact zmod2_vec_add_self (fun _ => 1)

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.XORCircuitToolkit
