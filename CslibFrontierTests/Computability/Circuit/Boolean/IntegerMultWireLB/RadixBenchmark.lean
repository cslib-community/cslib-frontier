/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Boolean.IntegerMultWireLB.RadixBenchmark

/-!
# Tests for RadixBenchmark
-/

namespace Cslib.Circuits.Boolean.IntegerMultWireLB.Tests

open Cslib.Circuits.Boolean.IntegerMultWireLB

/-- Smoke test for `exists_radix_oneHotShift_circuit`. -/
example : ∃ (C : ArbCircuit 4 7), C.depth ≤ 2 + 1 ∧ C.ComputesOneHotShift := by
  have h := exists_radix_oneHotShift_circuit (n := 4) (d := 2) (by omega) (by omega)
  rcases h with ⟨C, hdepth, hcomp, _⟩
  exact ⟨C, hdepth, hcomp⟩

end Cslib.Circuits.Boolean.IntegerMultWireLB.Tests
