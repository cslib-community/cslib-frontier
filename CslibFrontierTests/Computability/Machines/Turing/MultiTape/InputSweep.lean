/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Machines.Turing.MultiTape.InputSweep

/-!
# Tests for machines that sweep their input

A module client of `CslibFrontier.Computability.Machines.Turing.MultiTape.InputSweep`: the machine
with no work tapes that moves right while it reads a symbol and halts on the first blank sweeps its
input.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.InputSweep

open Cslib Turing Turing.MultiTapeTM

/-- The machine with no work tapes that moves right while it reads a symbol and halts on a blank. -/
def reader : MultiTapeNTM 0 Bool Unit where
  q₀ := ()
  Tr _ s _ a := a = ⟨.pos, Fin.elim0, none, if s.isSome then some () else none⟩

example : reader.SweepsInput := by
  rintro q s w a rfl
  refine ⟨rfl, fun h => ?_⟩
  cases s <;> simp_all

end CslibFrontierTests.InputSweep
